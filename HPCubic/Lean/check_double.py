"""Adversarial boundary tests of the offers against the Python menu."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import every


def packed(b, a):
    # For fixed b,a, put as many targets as possible before every cut.
    # A proper prefix has weight strictly greater than the total weight.
    weight = 5*b-3*a
    counts = [0]+[(5*j-weight-1)//3 for j in range(1, b)]+[a]
    return tuple(y-x for x, y in zip(counts, counts[1:]))


def run():
    margin = []
    tests = 0
    for length in range(191, 229):
        for phase in range(4):
            c = next(c for c in range(3, 7) if (phase+c-1) % 4 == 2)
            q = length-c
            h = 5*(q+2)//8+1-4
            guarantee = 6*h-16-3*q
            margin.append(10*guarantee - 3*(5*length//3)-1)
            for loan in (0, 1):
                b = length-loan
                if b >= 228:
                    continue
                a = 5*b//3
                rows = [(0,)*(b-1)+(a,)]
                if length in (191, 192, 226, 227, 228):
                    rows.append(packed(b, a))
                for row in rows:
                    size, value = every.optimize((0,)*loan+row, phase, coupled=True,
                                                  wide=True, sharp="shift")
                    assert 1 <= size-loan <= b
                    assert value >= guarantee, (b, phase, loan, value, guarantee)
                    tests += 1
    assert min(margin) == 115
    large = []
    for b in range(228, 260):
        for s in range(4):
            c = every.before(s)
            assert 2 <= c <= 5 and (s+c-1) % 4 == 2
            h = 5*b//8+1-c-2
            large.append(10*(6*h-32-3*(b-c)) - 3*(5*b//3)-1)
    assert min(large) == 0
    print(f"{tests} optimizer comparisons, {len(large)} large phase checks, "
          f"minimum margins {min(margin)} and {min(large)}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("the regression requires assertions")
    run()
