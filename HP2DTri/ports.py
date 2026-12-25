"""Exterior-neighbor and line-count upper bounds on triangular H sets."""

from math import isqrt
from functools import cache


@cache
def options(h):
    """Map sum of the component allowances to least possible line cost."""
    if h == 0:
        return ((0, 0),)
    best = {}
    for t in range(1, h + 1):
        b = 1 + isqrt(12 * t - 4)
        j = min(3, 2 * t - b)
        for s, x in options(h - t):
            best[s + j] = min(best.get(s + j, 3 * h + 1), x + b)
    return tuple(sorted(best.items()))


def boundary(h, ports):
    return min(max(x, ports - s) for s, x in options(h))


def upper(g):
    h = len(g) + 1
    if h == 1:
        return 0
    z = sum(i == 0 for i in g)
    l = sum(i >= 2 for i in g)
    r = sum(a != 0 and b == 0 for a, b in zip([1] + list(g), g))
    conflict = (4 * h + 3 - r - l - (g[0] != 0) - (g[-1] != 0)) // 2
    return min(conflict, 3 * h - z - boundary(h, h - 1 - z + l))


def check():
    from checks import maps
    from itertools import product
    from rows import ends

    tested = 0
    for n in range(11):
        allmaps = set(maps(n))
        for w in map("".join, product("HP", repeat=n)):
            m = sum(
                1 << (i * n + j)
                for i in range(n)
                for j in range(i - 1)
                if w[i] == w[j] == "H"
            )
            opt = max((m & c).bit_count() for c in allmaps)
            assert opt <= upper(ends(w)[1]), w
            tested += 1
    print(tested, "exact comparisons")
    for h in range(1, 71):
        for p in range(2 * h + 1):
            b = boundary(h, p)
            assert b >= 1 + isqrt(12 * h - 4) and 4 * b >= 3 * p
    print("Checked h through 70")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
