"""Recount actual pair prices at the stronger outside-block threshold."""
from collections import Counter
from itertools import product
from random import Random


def inspect(A, B, stats):
    # Keep the earliest doubles on each side first. Sort chosen indices
    # back into their original order for the actual reversed matching.
    n = min(len(A), len(B))
    def choose(a):
        return [a[i] for i in sorted(sorted(range(len(a)), key=lambda i: -a[i])[:n])]
    x, y = choose(A), choose(B)
    price = sum(2+i*j for i, j in zip(x, reversed(y)))
    b, d, s, u = len(A), A.count(2), sum(B), len(B)
    j, l = min(n, d), min(n, B.count(2))
    assert price >= max(2*(n+j+l), 3*n+j+l)
    W = max(price//2+1, 3*d)
    k = max(0, B.count(1)-2)
    stats["comparisons"] += 1
    if 6*b+d >= 3*W+k+1:
        assert s+d < W
        stats["applicable"] += 1
        stats["strict threshold gain"] += 2*b+d < W+k+2
        stats["tight"] += s+d == W-1
        if 2*b+d < W+k+2 and 2*(n+j+l) < 3*n+j+l:
            stats["extra half contacts used"] += 1


if __name__ == "__main__":
    assert __debug__
    stats = Counter()
    strings = [a for n in range(9) for a in product((1, 2), repeat=n)]
    for a, b in product(strings, repeat=2):
        inspect(a, b, stats)
    rng = Random(3106)
    for _ in range(20000):
        inspect(rng.choices((1, 2), k=rng.randrange(1, 60)),
                rng.choices((1, 2), k=rng.randrange(1, 60)), stats)
    assert stats["extra half contacts used"]
    print(dict(stats))
