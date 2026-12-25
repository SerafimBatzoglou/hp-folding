"""Independent numerical replay of the score 26 test with actual partitions and edge counts."""
from functools import lru_cache
from audit_mass import fixed, packed, stats
from audit_site_cut import parts
from audit_swing_runs import best, pair_limit
from audit_twins import check, excess, verify


@lru_cache(None)
def capacity(y, t):
    assert y >= 17 and 0 <= t <= 12
    j = 9
    sizes = []
    for start, stop in [(0, 5), (5, j), (j, 13), (13, y+1)]:
        sizes.append(max([0]+[s for s in range(1, 49)
                              if best(t, s, start, y+1-stop) <= 12]))
    assert sizes[0]+t <= 12 and sizes[3]+t <= 12
    if t >= 9:
        assert sum(sizes)+2*t <= 30
    if t >= 10:
        assert sum(sizes)+2*t <= (29 if y >= 18 else 30)
    return sum(sizes)


@lru_cache(None)
def reprice(W, a, b, x, y, E, F, l, r, q, g, B, M):
    assert min(E, F) >= 1 and E <= 48
    d = x-max(g, (q-l+1)//2)
    if d < 0:
        stats["negative remaining doubles"] += 1
        return -1
    h = max(i for i in range(W) if i + min(y, i-(x-(q-l+1)//2)) < W)
    c, k = M, b-y
    if 3*x <= W:
        top = 2*(W-1)-b-y-x
        n = next(i for i in range(W) if 6*i >= 3*W+k+1)
        if 2*n + 2*x-q+l < a:
            c = min(c, top)
        elif 2*n <= a:
            c = min(c, top+1)
    if y >= 17:
        sizes = [t for t in range(13) if t+capacity(y, t) >= E-d]
        limit = min(12, max(8, 30-E+d), max(9, (29 if y >= 18 else 30)-E+d))
        assert all(t <= limit for t in sizes)
        h = min(h, d+limit)
    if min(h, c) <= 0:
        return -1
    assert W <= 2*y
    T = d+pair_limit(W, y)
    bound = -1
    for p in range((E+h-1)//h, E+1):
        if p == 3 and y >= 17 and E > d+21:
            stats["three groups"] += 1
            continue
        for u in range((F+c-1)//c, min(F, p+l+r)+1):
            if p > u+b-(F+1)//2:
                continue
            delta = a+b-(a-x)*k
            if 2*(fixed(E, F, h, c, p, u)+p*u)+max(0, delta) > B:
                continue
            ys = packed(F, c, u)
            for t in range(1, h+1):
                cap = min(t, T-t)
                if not (p-1 <= E-t <= (p-1)*cap):
                    continue
                xs = (t,)+packed(E-t, cap, p-1)
                assert sum(xs) == E and sum(ys) == F
                assert all(t+i <= T for i in xs[1:])
                stats["explicit partitions"] += 1
                z = sum(min(i, j) for i in xs for j in ys)
                if 2*(z+p*u)+max(0, delta) > B:
                    continue
                if 2*((q-x)*r-q+z-p*u)+delta > B:
                    stats["rounded exclusions"] += 1
                    continue
                bound = max(bound, 8*(B-2*z+min(p, q-g)*u))
    return bound


def examine(N, L, W, a, b, D, q, I, first, edges, M, bill):
    def refine(q, x, y, l, r, f, n, m, singles, right, ceiling):
        A, B = l-n, r-m
        E, F = N+q-r-edges, L+q-l-edges
        assert l-singles <= x-q+f+l
        for g in range(m, min(x, y, q-l, (q-B)//2)+1):
            if edges == 2*q and b == y and 2*g+l-singles > 2*x:
                stats["tie exclusions"] += 1
                continue
            left = excess(l-singles, max(0, y-q+g))
            for c in range(min(q-2*f-A, r)+1):
                for d in range(min(q-2*g-B, l)+1):
                    if f+c > g+B+d:
                        stats['paired exclusions'] += 1
                        continue
                    i, j = q-2*f-A-c, q-2*g-B-d
                    prod = (q-f)*(q-g)+f*g-c*j-d*i
                    second = A*(q-g-j)+(f+c)*B+n*d+c*m
                    cost = prod+second-3*q+2*f+2*g+i+j+max(i, j)-min(f-n, g-m)
                    # Use both products directly at the actual short counts.
                    alt = (q-f-i)*(q-g-j)+f*g+second-2*(q-f-i-g-j)
                    alt -= min(f+c-n, g+d-m)+min(f-n, g-m)
                    if min(g+r, f+l) >= 3:
                        zero = (f+A)*(g+B)+f*g+A*(g+B)+f*B
                        zero -= 2*(f+g+A+B-q)+2*min(f-n, g-m)
                        assert zero <= alt
                        stats["zero comparisons"] += 1
                    value = 8*(max(cost, alt)+left+right)
                    if 8*(cost+left+right) <= ceiling < value:
                        stats["second product wins"] += 1
                    stats["short assignments"] += 1
                    if value <= ceiling:
                        stats["needs slots"] += 1
                        top = reprice(W, a, b, x, y, E, F, l, r, q, g, bill, M)
                        assert value > top, (N, L, a, b, q, edges, l, r, f, g, n, m,
                                             singles, c, d, value, top)
    check(N, L, W, a, b, D, q, I, first, edges, M, bill, refine=refine, parts=parts)


def numerical(N, W):
    stats.clear()
    reprice.cache_clear()
    print(N, verify(N, W, priority=True, demand=True, check=examine),
          dict(stats), reprice.cache_info(), flush=True)


if __name__ == "__main__":
    assert __debug__
    for y in range(17, 37):
        for t in range(13):
            capacity(y, t)
        # Test every allocation of the midpoints to two intervening arcs.
        possible = {(r, s) for r in range(13) for s in range(13)
                    if any(best(r, s, u, y-u) <= 12 for u in range(y+1))}
        assert max(i+j+k for i, j in possible for k in range(13)
                   if (i, k) in possible and (j, k) in possible) <= 21
    print(capacity.cache_info())
    numerical(73, 26)
