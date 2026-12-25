"""Check threshold choices and coordinates using integers and direct FCC walks."""
from collections import Counter
from pathlib import Path
from subprocess import run


def step(k):
    if k >= 12:
        return (0, 0, 0)
    x, y = 1-2*((k//2) % 2), 1-2*(k % 2)
    return [(x, y, 0), (x, 0, y), (0, x, y)][k//4]


def check(text):
    seen = Counter()
    for line in text.splitlines():
        tag, *xs = line.split()
        seen[tag] += 1
        i, *args = map(int, xs)
        if tag == "S":
            vals = [(13*i+j*j+3*j) % 36 for j in range(6) if (i+j) % 7]
            ok = [7] + [x for x in vals if x % 5 != 4]
            # The last witness attaining the best objective wins.
            assert args == [op(reversed(ok), key=lambda x: x//3) for op in (min, max)]
        elif tag == "D":
            a, b, le = args
            assert le == int(a % (2**i) <= b % (2**i))
        else:
            a, b = step(i % 16), step(i//16)
            end = tuple(x+y for x, y in zip(a, b))
            path = [(0, 0, 0), a, end]
            if tag == "V":
                size = 2
                if len(set(path)) == 3:
                    size = 3 + int(sum(x*x for x in end) == 2)
                assert args == [size, 2, 2], line
            else:
                assert tag == "P"
                j, *c = args
                assert tuple(c) == (path[j] if j < 3 else path[0]), line
    assert seen == dict(S=252, D=320, V=256, P=1280)
    print("Checked 504 candidate scans, 320 comparisons, 768 step inputs and 1280 sites.")


if __name__ == "__main__":
    result = run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                  "--run", "RecoverCostCheck.lean"], cwd=Path(__file__).resolve().parent,
                 text=True, stdout=-1, check=True)
    check(result.stdout)
