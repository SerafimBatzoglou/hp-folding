"""Sample the real-degree comparison and test the update at equality in the loss bounds."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
from subprocess import run

from expander_check import BASE, D, query

DEG = BASE*D


def move(v, code):
    tag, p = divmod(code, DEG)
    if not (tag & 8):
        return v, code
    if (tag & 3) == 1:
        w, q = (v ^ 1 if v < 2 else v), p
    else:
        # All four copies have the same owner, so equality and global agree.
        w, q = query(4, v, p, not (tag & 4))
    return w, (tag ^ 4)*DEG+q


def expected(k, h, b, *word):
    v, reverse = 2+k, []
    for p in word[:h]:
        w, q = move(v, p)
        assert move(w, q) == (v, p)
        reverse.append(q)
        v = w
    score = v+2
    for q in reverse[::-1]:
        tag, i = divmod(q, DEG)
        score = 5*score+tag+i % 13
    opinion = int(score % 7 < 3)
    return v, v, opinion, b, str(opinion != b).lower()


def arithmetic():
    tests = 0
    for s in (1, 2, 3, 16):
        c = 12*16*DEG
        ell = (2*s*s)**2*(6+4*64*BASE)
        t = 3072*(6*c*ell+5*s+2*ell)+1
        for a, d in product([F(0), F(1, 9*t), F(1, 2*t), F(1, t), F(1, 2), F(1)],
                            [F(0), F(1, t*t), F(1, 2*t), F(1, t), F(2, t), F(1, c), F(1)]):
            smallest = F(min(1, t*d), 2*ell)
            for u in (smallest, 2*smallest, F(1, 2*ell), F(1)):
                x = min(1, c*d/a) if a else 1
                y = min(1, c*d+5*s*u)
                z = min(1, x+y)
                assert min(2*a, F(1, t))*z <= u/3072
                tests += 1
    return tests


def main():
    rng = Random(4192)
    cases = []
    for k, h, b, top in product(range(2), range(4), range(2), range(16)):
        word = [top*DEG+rng.randrange(DEG), rng.randrange(16*DEG), rng.randrange(16*DEG)]
        cases.append([k, h, b]+word)
    data = "".join(" ".join(map(str, c))+"\n" for c in cases)
    result = run(["lake", "env", "lean", "-M3500", "-DautoImplicit=false", "-DwarningAsError=true",
                  "--run", "CompareCheck.lean"], input=data, text=True, stdout=-1, check=True,
                 cwd=Path(__file__).resolve().parent)
    rows = result.stdout.splitlines()
    assert len(rows) == len(cases)
    for row, case in zip(rows, cases):
        out = list(map(str, expected(*case)))
        assert row.split() == out, (case, row, out)
    print(len(rows), "Lean input checks,", arithmetic(), "rational update cases")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
