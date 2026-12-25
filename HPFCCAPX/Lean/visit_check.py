"""Compare the Lean signed walks with the original s,t,z stack generator."""
from pathlib import Path
from subprocess import check_output
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
from strips import Stack, near


def check():
    lines = check_output(["lake", "env", "lean", "-DautoImplicit=false",
                          "-DwarningAsError=true", "--run", "VisitCheck.lean"],
                         text=True, cwd=here).splitlines()
    rows = iter(lines)
    stack = Stack([5000+2160+i for i in range(216)])
    for i in (0, 1, 107, 215, 216):
        x = stack.at(i)
        left = x-stack.at(i-1)
        right = stack.at(i+1)-x
        slab = -3+i//2
        path = list(stack.part(slab-1, i-2, -8))[-2*left:]
        path += list(stack.part(slab, i, -8))[:1+2*right]
        for route in (path, path[::-1]):
            used = set()
            prev = None
            for p in route:
                c, a, b, d = next(rows).split()
                assert (c == "H") == stack.black(p)
                pt = (int(a)+x, int(b), int(d)+x)
                assert pt == p and pt not in used
                if prev is not None:
                    assert near(prev, pt)
                prev = pt
                used.add(pt)
    assert next(rows, None) is None
    print(f"10 signed visits, {len(lines)} Lean letters and sites match")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check()
