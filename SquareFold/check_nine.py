"""Finite boundary cases for maximum parity-run length nine."""

from functools import lru_cache
from itertools import combinations
from collections import Counter
from math import ceil


@lru_cache(None)
def good(r, a, b):
    # Select a and b large runs, ignoring any others.
    return min(
        len({(i + j) % r for i in x for j in y if ((i - j - 1) % r) % 2 == 0})
        for x in combinations(range(r), a)
        for y in combinations(range(r), b)
    )


def parts(r, total, limit=9):
    if total < r or total > limit * r:
        return
    if r == 0:
        yield ()
    else:
        for x in range(1, limit + 1):
            for tail in parts(r - 1, total - x, x):
                yield (x,) + tail


@lru_cache(None)
def perms(x):
    # Generate permutations, without repeats even for many singleton runs.
    if not x:
        return [()]
    return [
        (y,) + tail
        for i, y in enumerate(x)
        if not i or x[i - 1] != y
        for tail in perms(x[:i] + x[i + 1 :])
    ]


def verify(x, y, goal):
    r = len(x)
    num = 0
    for u in perms(x):
        if any(u < u[i:] + u[:i] for i in range(1, r)):
            continue
        for v in perms(y):
            num += 1
            for s in range(r):
                # Cut before run s, in the list X0,Y0,X1,Y1,...
                heights = []
                for k in range(r):
                    a, b = (s + k) % (2 * r), (s - 1 - k) % (2 * r)
                    if a % 2:
                        a, b = b, a
                    heights.append(min(u[a // 2], v[b // 2]))
                if sum(heights) + r - 1 + int(max(heights[::2]) >= 2) >= goal:
                    break
            else:
                raise AssertionError((u, v, goal))
    return num


def check():
    checks = Counter()
    for r in range(1, 14):
        for m in range(max(19, r), 9 * r + 1):
            for e in range(2):
                if m + e > 9 * r:
                    continue
                goal = (6 * m + 3 + 3 * e + 7) // 8

                def enough(z, hits):
                    return z + hits + r * (2 * (r // 2)) > (goal - 1) * r

                lower = r * r + ((m - r) * (m + e - r) + 7) // 8
                if enough(lower, 0):
                    continue
                assert r % 2
                if enough(lower, good(r, ceil((m - r) / 8), ceil((m + e - r) / 8))):
                    continue
                for x in parts(r, m):
                    totals = [sum(min(i, j) for i in x) for j in range(10)]
                    for y in parts(r, m + e):
                        z = sum(totals[j] for j in y)
                        if enough(z, 0) or enough(
                            z, good(r, r - x.count(1), r - y.count(1))
                        ):
                            continue
                        checks[r, m, e] += verify(x, y, goal)
    print(sum(checks.values()), sorted(checks.items()))


if __name__ == "__main__":
    check()
