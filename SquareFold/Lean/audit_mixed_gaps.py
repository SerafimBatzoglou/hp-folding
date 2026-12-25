"""Independent check of the empty-interval assumptions and all trace steps.
The proof generator and Lean are not used by this script.
"""

import re
from collections import Counter
from pathlib import Path
from audit_mixed_edges import test


def boundaries(i, e):
    j = i + e
    facts = [(j, 0, 0, i, 1), (j, 1, 2, i, 0), (j, 0, 1, i, 0), (j, 1, 1, i, 1)]
    if e >= 2:
        facts.append((j - 1, 1, 0, i + 1, 0))
    return facts


def check(n, a, t, z, two):
    src = Path(f"SquareFold/MixedGap{n}A{a}K{t}Z{z}.lean").read_text()
    expected = {(z, 0, z)}
    if two:
        for first in range(1, z + 1):
            for second in range(first, n - (z + 1 - first) + 1):
                expected.add((first - 1, second, z - first))
    stats = Counter()
    for m in re.finditer(
        r'GapCell (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) := by[^"]+?mixed_replay w q \[([^\]]+)\] "([^"]+)"',
        src,
    ):
        b, x, k, e, j, g = map(int, m.groups()[:6])
        assert (b, x, k) == (n, a, t)
        expected.remove((e, j, g))
        l, r = boundaries(0, e), boundaries(j, g)
        assert m[7].split(",") == [
            f"{side}{i}" for side, row in [("l", l), ("r", r)] for i in range(len(row))
        ]
        stats += test(m[8].splitlines(), n, a, t, l + r)
    assert not expected
    return stats


if __name__ == "__main__":
    assert __debug__
    print(
        check(20, 27, 14, 8, False)
        + check(18, 28, 13, 8, True)
        + check(16, 28, 12, 6, True)
        + check(16, 24, 12, 7, False)
        + check(16, 25, 12, 6, False)
        + check(19, 25, 13, 7, False)
        + check(15, 25, 11, 6, True)
        + check(17, 26, 12, 7, True)
        + check(15, 26, 11, 5, True)
        + check(14, 25, 11, 6, True)
    )
