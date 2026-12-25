"""Test the multiple-slot recurrence against physical cyclic chains.

Coordinates here are halved. Each side separately has spacing two.
The samples allow a center to equal a midpoint or sit one unit away.
"""
from functools import lru_cache
from itertools import combinations
from random import Random
from collections import Counter


def direct(period, centers, mids):
    """Enumerate endpoint pairs, then use the exact Approach relation."""
    pairs = [(x, y + (period if x > y else 0), left)
             for left, a, b in ((True, centers, mids), (False, mids, centers))
             for x in a for y in b if x != y]
    best = []
    for a, b, left in sorted(pairs, key=lambda p: p[1]-p[0]):
        length = 1
        for x, y, inner_left, n in best:
            if n < length:
                continue
            u = (x-a) % period
            v = b-a-u-(y-x)
            if inner_left == left:
                valid = u >= 2 and v >= 2
            else:
                valid = u >= (1 if inner_left else 2) and v >= (2 if inner_left else 1)
            if valid:
                length = n+1
        best.append((a, b, left, length))
    return max((n for x, y, _, n in best if y-x <= period-2), default=0)


def prefix_bound(period, centers, mids):
    """Maximize the sufficient count over all cuts using only prefixes."""
    n, a = len(mids), len(centers)
    x = [sum(z < t for z in centers) for t in mids]
    y = [sum(z <= t for z in centers) for t in mids]
    isolated = [z for z in centers if all((z-t) % period not in (0, 1, period-1) for t in mids)]
    f = [sum(z < t for z in isolated) for t in mids]
    for v, size in ((x, a), (y, a), (f, len(isolated))):
        v.extend([w+size for w in v])

    @lru_cache(None)
    def test(i, j, want, left, outside):
        spare = j-i-want
        for skip in range(spare+1):
            l, r = (i, i+1+skip) if left else (j-1-skip, j)
            for take in range(1, want+1):
                last = take == want
                if last and skip != spare:
                    continue
                full_l, full_r = (outside, not last) if left else (not last, outside)
                low = x[l]+1 if full_l else y[l]
                high = y[r]-1 if full_r else x[r]
                if max(high-low, f[r]-f[l]) < take:
                    continue
                if last:
                    return True
                u, v = (r, j-take+1) if left else (i+take-1, l)
                if test(u, v, want-take, not left, False):
                    return True
        return False

    for t in range(min(n, a), 0, -1):
        if any(test(i, i+n, t, left, True) for i in range(n) for left in (True, False)):
            return t
    return 0


def examples():
    for period in range(4, 11):
        choices = [xs for r in range(1, period//2+1) for xs in combinations(range(period), r)
                   if all(y-x >= 2 for x, y in zip(xs, xs[1:]+(period+xs[0],)))]
        for a in choices:
            for b in choices:
                yield period, a, b
    rng = Random(69200)
    for _ in range(200):
        period = rng.randrange(60, 92)

        def sample(k):
            xs = sorted(rng.sample(range(period-k), k))
            return tuple(x+i for i, x in enumerate(xs))
        yield period, sample(rng.randrange(24, 31)), sample(rng.randrange(12, 17))


if __name__ == "__main__":
    assert __debug__
    counts = Counter()
    for period, a, b in examples():
        lower = prefix_bound(period, a, b)
        real = direct(period, a, b)
        assert lower <= real, (period, a, b, lower, real)
        counts["examples"] += 1
        counts["sharp"] += lower == real
        counts["coincidences"] += bool(set(a).intersection(b))
        counts["at least 12"] += lower >= 12
    print(counts)
