"""Check the full two-block comparison by interval difference constraints.

No generated Lean lemmas, solver or extracted proof hints are used here.
Coordinates are prefixes with x[18] = x[0] + 34. Larger populations
can be reduced to 34 by dropping centers. An entry d[i][j] is an
upper bound on x[j] - x[i].
"""
from collections import Counter

N = 18
stats = Counter()


def tighten(d, i, j, bound):
    if d[i][j] <= bound:
        return d
    if d[j][i] + bound < 0:
        return None
    # The old matrix is transitively closed. A shortest simple path
    # can cross the newly added directed edge at most once.
    return [[min(old, row[i]+bound+d[j][t]) for t, old in enumerate(row)]
            for row in d]


def contradicted(d, choices):
    stats["nodes"] += 1
    if d is None:
        return True
    keep = []
    for left, right in choices:
        i, j, b = left
        k, l, c = right
        if d[i][j] <= b or d[k][l] <= c:
            continue
        if d[j][i] < -b:
            return contradicted(tighten(d, *right), choices)
        if d[l][k] < -c:
            return contradicted(tighten(d, *left), choices)
        keep.append((left, right))
    if not keep:
        return False
    left, right = keep.pop()
    stats["branches"] += 1
    return all(contradicted(tighten(d, *edge), keep) for edge in (left, right))


def check(r, gap):
    # Start with nondecreasing prefixes of total 34.
    d = [[34 if j > i else 0 for j in range(N+1)] for i in range(N+1)]
    d = tighten(d, N, 0, -34)
    d = tighten(d, 0, r-1, 0)
    d = tighten(d, r+gap, gap+9, 0)
    for i in range(14):
        d = tighten(d, i, i+5, 15)
        if d is None:
            return True
    choices = []
    for i in range(N):
        for j in range(i+1, N):
            for k in range(j, N):
                l = k+6-(j-i)
                if not k < l <= N:
                    continue
                # Retain the intervening and complementary midpoints.
                a, b = k-j+1, N-l+i+1
                assert a+b == 14 and min(a, b) > 0
                choices.append(((i, j, a+1), (k, l, b+1)))
                choices.append(((i, j, b+1), (k, l, a+1)))
    return contradicted(d, choices)


def columns(left, cap=10, prefix=()):
    if left == 0:
        yield prefix
    for i in range(1, min(cap, left)+1):
        yield from columns(left-i, min(i, 17-i), prefix+(i,))


def first_slot(n, a, t):
    d = [[a if j > i else 0 for j in range(n+1)] for i in range(n+1)]
    d = tighten(d, n, 0, -a)
    d = tighten(d, 1, 0, -t)
    d = tighten(d, 0, n-13, 15)
    d = tighten(d, 14, 1, 15-a)
    for i in range(1, 14):
        for k in (i, 14-i):
            if t >= k:
                d = tighten(d, i, i+n-13, 15-k)
                if d is None:
                    return True
    return False


if __name__ == "__main__":
    assert __debug__
    for r in (5, 6):
        for gap in range(9):
            assert check(r, gap), (r, gap)
            stats["placements"] += 1
    assert first_slot(17, 34, 12)
    assert first_slot(18, 33, 10)
    for total in range(17, 28):
        for ys in columns(total):
            for t in range(1, 12):
                assert sum(min(t, y) for y in ys) >= sum(min(t, y) for y in (10, 7, total-17))
                stats["column checks"] += 1
    print(dict(stats))
