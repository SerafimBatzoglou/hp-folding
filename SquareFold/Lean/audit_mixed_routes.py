"""Audit arbitrary mixed rows, including blocked centers and repeated cuts.
The oracle enumerates subsets and seams without using prefix counts or routes.
"""

from bisect import bisect_left
from functools import lru_cache
from itertools import combinations
from random import Random
from collections import Counter


def brute(P, U, V, S):
    for k in range(min(len(U), len(V)), 0, -1):
        for R in combinations(V, k):
            sites = {z % P for y in R for z in ((y - 1,) if y in S else (y - 1, y + 1))}
            valid = [
                x for x in U if (x + 1) % P not in sites and (x - 1) % P not in sites
            ]
            for C in combinations(valid, k):
                word = [x in C for x in sorted(C + R)]
                if any(
                    all(
                        word[(i + j) % (2 * k)] != word[(i - 1 - j) % (2 * k)]
                        for j in range(k)
                    )
                    for i in range(k)
                ):
                    return k
    return 0


def route(P, U, V, S):
    n = len(V)
    v = [z + p * P for p in range(1, 3) for z in V]
    x = [z + p * P for p in range(4) for z in U]
    X = [bisect_left(x, z - 2) for z in v]
    Y = [bisect_left(x, z + (2 if z % P in S else 4)) for z in v]

    @lru_cache(None)
    def best(i, j, left):
        value = 0
        for u in range(1, j - i + 1):
            have = X[i + u] - Y[i] if left else X[j] - Y[j - u]
            for size in range(1, min(have, j - i + 1 - u) + 1):
                a, b = (i + u, j + 1 - size) if left else (i + size - 1, j - u)
                value = max(value, size + best(a, b, not left))
        return value

    return max(best(i, i + n, b) for i in range(n) for b in (True, False))


def sample(rng, P):
    positions = list(range(0, P, 2))
    rng.shuffle(positions)
    result = []
    cap = rng.randrange(1, 8)
    for x in positions:
        if all((x - y) % P not in (2, P - 2) for y in result):
            result.append(x)
        if len(result) == cap:
            break
    return sorted(result)


if __name__ == "__main__":
    rng = Random(200)
    hist = Counter()
    for _ in range(6000):
        P = 2 * rng.randrange(3, 19)
        U, V = sample(rng, P), sample(rng, P)
        S = {y for y in V if rng.randrange(2)}
        a = route(P, U, V, S)
        b = brute(P, U, V, S)
        assert a <= b, (P, U, V, S, a, b)
        hist[b - a] += 1
    print("Oracle minus route", hist)
