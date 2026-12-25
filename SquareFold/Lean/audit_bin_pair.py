"""Direct tests of the two-bin projection and constrained concentration."""
from bisect import bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from random import Random

from audit_swing_runs import best, formula
from audit_whole_units import heads


def physical(x, y, sign, stats):
    if not x or not y:
        return
    centers = set()
    for z in x:
        if z-2 not in centers:
            centers.add(z)
    h = heads(tuple(sorted(-sign*z for z in y)))
    labels = sorted(-z for z in h)
    ends = set(labels)
    mids = [sign*z+1 for z in y if sign*z not in ends]
    assert all(v+1 in ends for v in mids)
    groups = defaultdict(list)
    for z in x:
        if z-1 not in y and z+1 not in y:
            groups[labels[bisect_right(labels, sign*z) % len(labels)]].append(z)
    loss = sum(z not in centers for part in groups.values() for z in part)
    for i, j in combinations(sorted(groups), 2):
        r, s = groups[i], groups[j]
        a = [sign*z for z in r if z in centers]
        b = [sign*z for z in s if z in centers]
        assert len(a)+len(b)+loss >= len(r)+len(s)
        def key(z):
            return (z < i-1, z)
        assert all(key(z) < key(j-1) for z in b)
        assert all(key(z) >= key(j-1) for z in a)
        low = [z for z in mids if key(z) < key(j-1)]
        high = [z for z in mids if key(z) >= key(j-1)]
        assert all(key(z) < key(k) for z in low for k in b)
        assert all(key(z) < key(k) for z in high for k in a)
        t = best(len(a), len(b), len(low), len(high))
        if t < len(mids):
            assert len(r)+len(s) <= loss+formula(t, len(mids))
            stats["active"] += 1
        stats["pairs"] += 1
        stats["equal lengths"] += len(r) == len(s)


@lru_cache(None)
def partitions(n, m):
    if n == 0:
        return [()]
    return [(i,)+tail for i in range(1, min(n, m)+1) for tail in partitions(n-i, i)]


def packed(n, h):
    if not n:
        return []
    return [h]*(n//h)+[n % h]


def area(xs, ys):
    return sum(min(i, j) for i in xs for j in ys)


def numerical(stats):
    xs = [p for n in range(1, 12) for p in partitions(n, n)]
    for x in xs:
        for y in xs:
            t = x[0]
            T = t+x[1] if len(x) >= 2 else 0
            cap = min(t, T-t)
            a = [t-1]+packed(sum(x)-len(x)-t+1, max(0, cap-1))
            b = packed(sum(y)-len(y), y[0]-1)
            lower = len(x)*len(y)+area(a, b)
            assert lower <= area(x, y)
            stats["partitions"] += 1
            stats["strict"] += area(a, b) > area(packed(sum(x)-len(x), t-1), b)


if __name__ == "__main__":
    assert __debug__
    stats = Counter()
    def inspect(n, mask):
        x, y = [tuple(i for i in range(p, n, 2) if mask >> i & 1) for p in (0, 1)]
        for sign in (-1, 1):
            physical(x, y, sign, stats)
            physical(y, x, sign, stats)
    for n in range(14):
        for mask in range(1 << n):
            inspect(n, mask)
    rng = Random(73)
    for _ in range(240):
        n = rng.randrange(25, 113)
        inspect(n, rng.getrandbits(n))
    numerical(stats)
    print(dict(stats))
