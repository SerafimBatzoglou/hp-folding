"""Independent integer checks of the one-contact margin for odd targets.

Enumerate actual match coordinates, including the two extreme spacings at
a switch. Then exhaust admissible center subsets of small periods against
both variants of each trimming bound. No generated proof data is read.
"""
from collections import Counter
from itertools import combinations, product

stats = Counter()


def offer(i, a, b):
    # Directed coordinates of the two heads and the occupied widths.
    if i:
        return a, -b-1, 0, 2
    return a-1, -b, 2, 0


def pairs(n):
    for x in (0, -n+2):
        for y in range(x+2, x+n-3, 2):
            for i in (True, False):
                a, b, l, r = offer(i, x, y)
                assert -n+5 <= a+b+2 <= n-5
                assert n+a+b >= 3 and -a-b-2 >= 1
                stats["matches"] += 1
                for u, v in combinations(range(x+2, y, 2), 2):
                    for j in (True, False):
                        # Partial advance is allowed only from double to center.
                        if u-x < (2 if j and not i else 4):
                            continue
                        if y-v < (2 if not j and i else 4):
                            continue
                        c, d, _, _ = offer(j, u, v)
                        delta = (c-a-l, d-b-r)
                        center, side = delta if j else delta[::-1]
                        if i == j:
                            assert center >= 4 and side >= 2
                            assert center % 2 == side % 2 == 0
                        else:
                            assert center >= 1 and side >= 3
                            assert center % 2 == side % 2 == 1
                            stats["switch at distance one"] += center == 1
                        assert y-x-1 == center+side+v-u+1
                        stats["transitions"] += 1
                        stats["tight inner end"] += v-u == 2


def counts(n):
    for mask in product((0, 1), repeat=n//2):
        if any(mask[i] and mask[i-1] for i in range(len(mask))):
            continue
        centers = [2*i for i, v in enumerate(mask) if v]
        for a, c in combinations(range(0, n+1, 2), 2):
            kept = sum(a+4 <= x <= c-4 for x in centers)
            left = sum(a+4 <= x < c for x in centers)
            right = sum(a < x <= c-4 for x in centers)
            total = sum(a <= x <= c for x in centers)
            assert total - kept <= 2
            assert total - (c in centers) - left <= 1
            assert total - (a in centers) - right <= 1
            stats["intervals"] += 1
            stats["two removed"] += total-kept == 2
            stats["both endpoints present"] += a in centers and c in centers


if __name__ == "__main__":
    for size in range(8, 66, 2):
        pairs(size)
        if size <= 26:
            counts(size)
    print(dict(stats))
