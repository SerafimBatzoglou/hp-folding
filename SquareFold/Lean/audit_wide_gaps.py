"""Check the scores 24, 31 and 32 gap and terminal-slot claims from all drawing options.

The search tries a longest allowed prefix at every index. A violated
drawing comparison branches on the two possible upper bounds. All
arithmetic uses integers. No solver or Lean source is required.
"""
from audit_arc_counts import tighten
from collections import Counter

stats = Counter()


def search(d, choices):
    stats['nodes'] += 1
    if d is None:
        return True
    candidate = d[0]
    pick, best = None, -1
    for left, right in choices:
        i, j, b = left
        k, l, c = right
        gain = min(candidate[j]-candidate[i]-b, candidate[l]-candidate[k]-c)
        if gain > 0 and gain > best:
            pick, best = (left, right), gain
    if pick is None:
        print("feasible prefixes", candidate)
        return False
    return all(search(tighten(d, *edge), choices) for edge in pick)


def inspect(n, a, *, first=0, gap=None, need=16, protected=None):
    # Larger populations can drop centers, keeping the specified
    # free group. Thus a centers suffice for both types of test.
    d = [[a if i < j else 0 for j in range(n+1)] for i in range(n+1)]
    d = tighten(d, n, 0, -a)
    if gap is not None:
        r, s, h = gap
        d = tighten(d, 0, r-1, 0)
        d = tighten(d, h, h+s-1, 0)
    def limit(i, j, required):
        # A protected boundary can be the origin lifted by one turn.
        lost = 1 if protected in (i, j % n) else 2
        return required-1+lost

    step = n+1-need
    bounds = [(i, i+step, limit(i, i+step, need)) for i in range(need)]
    if first:
        bounds.extend([(1, 0, -first), (need, 1, need+1-a)])
        for i in range(1, need):
            for k in (i, need-i):
                if k <= first:
                    bounds.append((i, i+step, need+1-k))
    for edge in bounds:
        d = tighten(d, *edge)
        if d is None:
            return True
    choices = []
    for i in range(n):
        for j in range(i+1, n):
            for k in range(j, n):
                l = k+step+1-(j-i)
                if k < l <= n:
                    u, v = k-j+1, n-l+i+1
                    assert u+v == need
                    for left, right in ((u, v), (v, u)):
                        choices.append(((i, j, limit(i, j, left)),
                                        (k, l, limit(k, l, right))))
    return search(d, choices)


def check_dozen():
    for n, a, t in [(14, 31, 11), (15, 29, 8), (16, 28, 8)]:
        assert inspect(n, a, first=t, need=12)
        stats['peaks'] += 1
    for n, a, r, s, p in [(16, 29, 4, 4, None), (16, 29, 5, 3, None),
                         (15, 30, 5, 3, None), (15, 30, 4, 4, 0)]:
        for h in range(r, n-s+1):
            assert inspect(n, a, gap=(r, s, h), need=12, protected=p)
            stats['gaps'] += 1
    assert inspect(16, 29, gap=(6, 1, 6), need=12)
    stats['single group'] += 1
    for p in (0, 4):
        assert inspect(16, 30, gap=(5, 1, 5), need=12, protected=p)
        stats['single group'] += 1
    print(24, stats)


if __name__ == '__main__':
    assert __debug__
    check_dozen()
    stats.clear()
    for n, a, t in [(19, 39, 15), (20, 38, 14), (20, 39, 12), (21, 37, 11),
                    (19, 41, 13), (21, 39, 10), (22, 38, 10), (22, 40, 9)]:
        assert inspect(n, a, first=t)
        stats['peaks'] += 1
    for n, a, r, s in [(20, 39, 6, 5), (20, 39, 7, 4), (21, 38, 6, 5),
                       (22, 39, 6, 5)]:
        for h in range(r, n-s+1):
            assert inspect(n, a, gap=(r, s, h))
            stats['gaps'] += 1
    # One group of seven leaves six internal slots empty.
    assert inspect(22, 39, gap=(7, 1, 7))
    stats['single group'] += 1
    print(stats)
