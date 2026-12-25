"""Audit abstract matchings, the reassignment of Y sites, and actual contacts."""

from itertools import product
from random import Random
from collections import Counter
from capacity import allocate, costs, draw, match
from strip import score


def direct(h, p):
    # Circular cut search by explicitly generating subsequences of the first arm.
    expanded = [i % 2 for i in h for _ in range(1 + (i % 2 == p))]
    n = len(expanded)
    best = 0
    for t in range(n):
        seq = expanded[t:] + expanded[:t]

        # Any nested matching is an anti-palindromic subsequence.
        def rec(i, j, z):
            nonlocal best
            best = max(best, z)
            if z + (j - i + 1) // 2 <= best:
                return
            for l in range(i, j):
                for r in range(j, l, -1):
                    if seq[l] != seq[r]:
                        rec(l + 1, r - 1, z + 1)
                        break

        rec(0, n - 1, 0)
    return best


def check(w, p, small, stats):
    h = [i for i, c in enumerate(w) if c == "H"]
    plan = match(h, p)
    if small:
        assert direct(h, p) == len(plan)
    n = len(w) + 4 + len(w) % 2
    a = allocate(h, p, plan, n)
    pairs = [(x, y) for left, x, yy in a for y in yy]
    assert len(set(pairs)) == len(pairs)
    assert len({y for x, y in pairs}) == len(pairs)
    assert all(x % 2 == p and y % 2 != p for x, y in pairs)
    assert len(pairs) >= len(plan) - costs(h, p)
    v = draw(w, a)
    assert score(w, v) >= len(pairs)
    assert all(abs(v[x][0] - v[y][0]) + abs(v[x][1] - v[y][1]) == 1 for x, y in pairs)
    for k, (left, x, ys) in enumerate(a):
        if len(ys) == 2:
            if k == 0:
                stats["double cap"] += 1
            elif left != a[k - 1][0]:
                stats["switch double"] += 1
            else:
                stats["other doubles"] += 1
    stats["words and orientations"] += 1


def run():
    stats = Counter()
    for size in range(1, 9):
        for gaps in product([2, 3, 4, 5, 6], repeat=size - 1):
            w = "H" + "".join("P" * (d - 1) + "H" for d in gaps)
            for p in range(2):
                check(w, p, size <= 5, stats)
    rng = Random(891)
    for _ in range(1000):
        w = (
            "P" * rng.randrange(4)
            + "H"
            + "".join(
                "P" * rng.randrange(1, 31) + "H" for _ in range(rng.randrange(2, 50))
            )
            + "P" * rng.randrange(4)
        )
        for p in range(2):
            check(w, p, False, stats)
    print(stats)


if __name__ == "__main__":
    run()
