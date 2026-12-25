"""Independent scalar audit of the shorter run range and integer tail."""
import json
from fractions import Fraction

from make_depth import ROOT, entries
import availability_replay as b
from availability_gain import LINES
import fourth_run

if not __debug__:
    raise RuntimeError("Enable assertions")


def prices():
    for targets, name in [(LINES, 'availability_weights.txt'),
                          (fourth_run.LINES, 'fourth_run_weights.txt'),
                          ([(443707, 414674, 207191, 0, 0)], 'low_match_weights.txt')]:
        rows = (ROOT/name).read_text().splitlines()
        assert len(rows) == len(targets)*27
        for i, row in enumerate(rows):
            yield targets[i//27], json.loads(row)


def direct(j, m):
    key = b.KEYS[j]
    if m < 1024:
        return 0 if m < 3 else b.reference(key, m)[0]
    k, l, p, s, v = key
    whole = (10*k-3)*65536-16*l*l-15*p*p-16*s*s-24*v*v
    # Worst deficit relative to the rounded slope over all possible remainders.
    cost = min((3840*p-1024*l+393216-whole//k)*r-131072 for r in range(k))
    return m*(whole//k)+cost


def check():
    table = [[direct(j, m) for m in range(1030)] for j in range(12)]
    for j, key in enumerate(b.KEYS):
        ar = table[j]
        assert list(entries(key)) == ar[:1027]+[ar[1027]-ar[1024]]
        for m in range(1024, 1030):
            assert ar[m] <= b.reference(key, m)[0]
    print("12,336 fields agree with geometric re-evaluation")
    old = b.depth
    b.depth = lambda j, m: table[j][m]*(b.UNIT//131072)
    try:
        values = []
        for p, row in prices():
            assert all(0 < w for k, w in row[2]) and min(row[3]) >= 0
            scale = b.UNIT*sum(w for k, w in row[2])
            g = b.evaluate(row, p, g=1)
            r = min(b.evaluate(row, p, r=1, streak=d) for d in (0, 1))
            run = min(b.evaluate(row, p, m) for m in range(3, 1024))
            u = [b.evaluate(row, p, m) for m in range(1024, 1030)]
            diff = {z-x for x, z in zip(u, u[3:])}
            assert len(diff) == 1
            values.append([Fraction(x, scale) for x in (g, r, run, min(u[:3]), diff.pop())])
        assert len(values) == 621
        mins = [int(min(v)*10**9) for v in zip(*values)]
        assert mins == [4184, 4184, 4183, 25639663, 75263]
        print("621 rows. Minima in billionths", mins)
    finally:
        b.depth = old


if __name__ == "__main__":
    check()
