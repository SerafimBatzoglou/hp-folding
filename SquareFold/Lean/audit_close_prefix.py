"""Recheck odd-target exclusions using all ordered endpoint prefixes.

The graph has two vertices per midpoint. An edge bounds the difference
of the counts. A feasible set of individual constraints gives a longest
allowed prefix vector. If a two-window comparison fails on that vector,
both possible repairs are checked recursively. No SMT or Lean input.
"""
from audit_arc_counts import tighten
from collections import Counter

stats = Counter()


def search(d, choices):
    # Propagate forced alternatives before splitting. An edge (i, j, u)
    # is impossible if the best bound back from j to i is below -u.
    stats["nodes"] += 1
    while d is not None:
        keep = []
        best, pick = 0, None
        candidate = d[0]
        for left, right in choices:
            i, j, u = left
            k, l, v = right
            if d[i][j] <= u or d[k][l] <= v:
                continue
            if d[j][i] < -u or d[l][k] < -v:
                d = tighten(d, *(right if d[j][i] < -u else left))
                stats["forced"] += 1
                break
            keep.append((left, right))
            gap = min(candidate[j]-candidate[i]-u, candidate[l]-candidate[k]-v)
            if gap > best:
                best, pick = gap, (left, right)
        else:
            if pick is None:
                return False
            return all(search(tighten(d, *edge), keep) for edge in pick)
    return True


def inspect(n, a, first=0, gap=0, need=13, second=None):
    # Larger populations can drop centers while preserving the stated
    # empty slots or retaining the designated isolated centers.
    width = n+1-need
    vertices = range(2*n+2)
    d = [[a if i < j else 0 for j in vertices] for i in vertices]
    bounds = [(2*n, 0, -a)]
    bounds.extend((i, i+1, 1) for i in range(0, 2*n+1, 2))
    if gap:
        bounds.append((0, 2*gap, 0))
    if second is not None:
        i, s = second
        bounds.append((2*i, 2*(i+s-1), 0))
    for i in range(2*need):
        bounds.append((i, i+2*width, need))
    if first:
        bounds.extend([(2, 1, -first), (2*need, 2, need-a)])
        for j in range(1, need):
            for k in {j, need-j}:
                if k <= first:
                    bounds.append((2*j+1, 2*(j+width), need-k-1))
    for edge in bounds:
        d = tighten(d, *edge)
        if d is None:
            return True
    choices = []
    for i in range(n):
        for j in range(i+1, n):
            for k in range(j, n):
                l = k+width+1-(j-i)
                if k < l <= n:
                    u, v = k-j+1, n-l+i+1
                    assert u+v == need
                    for left, right in ((u, v), (v, u)):
                        choices.append(((2*i, 2*j+1, left+1), (2*k+1, 2*l, right-1)))
                        choices.append(((2*i+1, 2*j, left-1), (2*k, 2*l+1, right+1)))
    return search(d, choices)


if __name__ == "__main__":
    assert __debug__
    for n, a, r in [(17, 32, 7), (17, 29, 8), (16, 30, 9), (15, 31, 10)]:
        assert inspect(n, a, first=r)
        stats["peaks"] += 1
    for n, a, j in [(17, 31, 4), (16, 32, 5), (16, 30, 6), (15, 31, 7)]:
        assert inspect(n, a, gap=j)
        stats["gaps"] += 1
    for n, a, cap, total in [(17, 31, 4, 7), (17, 30, 5, 8),
                              (16, 31, 6, 7), (15, 32, 7, 8)]:
        assert inspect(n, a, gap=cap)
        stats["global caps"] += 1
        for r in range((total+2)//2, cap+1):
            s = total+1-r
            for h in range(r, n-s+1):
                assert inspect(n, a, gap=r-1, second=(h, s))
                stats["pair placements"] += 1
    print(stats)
