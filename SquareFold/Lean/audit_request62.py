"""Independent numerical replay of the score 22 test with actual partitions and edge counts."""
from functools import lru_cache
from audit_mass import fixed, packed, stats
from audit_site_cut import parts
from audit_swing_runs import best, pair_limit
from audit_twins import check, excess, verify


@lru_cache(None)
def capacity(y, t):
    assert y >= 14 and 0 <= t <= 10
    j = 8
    sizes = []
    for start, stop in [(0, 4), (4, j), (j, 11), (11, y+1)]:
        sizes.append(max([0]+[s for s in range(1, 49)
                              if best(t, s, start, y+1-stop) <= 10]))
    assert sizes[0]+t <= 10 and sizes[3]+t <= 10
    if t >= 7:
        assert sum(sizes)+2*t <= 26
    if t >= 8:
        assert sum(sizes)+2*t <= (24 if y >= 15 else 25)
    return sum(sizes)


@lru_cache(None)
def reprice(W, a, b, x, y, E, F, l, r, q, g, B, M):
    assert min(E, F) >= 0 and E <= 31
    if not E or not F:
        return 8*B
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
    if y >= 14:
        sizes = [t for t in range(11) if t+capacity(y, t) >= E-d]
        limit = min(10, max(6, 26-E+d), max(7, (24 if y >= 15 else 25)-E+d))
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


def examine(N, L, W, a, b, D, q, I, first, edges, M, bill, *, pricing=reprice):
    def refine(q, x, y, l, r, f, n, m, singles, right, ceiling):
        A, B = l-n, r-m
        E, F = N+q-r-edges, L+q-l-edges
        assert l-singles <= x-q+f+l
        for g in range(m, min(x, y, q-l, (q-B)//2)+1):
            left = excess(l-singles, max(0, y-q+g))
            for c in range(min(q-2*f-A, r)+1):
                for d in range(min(q-2*g-B, l)+1):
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
                    # Sum a full singleton by second-only rectangle, then
                    # deduct one opening per row and column and at most j
                    # terminals. Use actual singletons, not a corner minimum.
                    extra = max(0, singles*j-singles-2*j)
                    value = 8*(max(cost, alt)+left+right+extra)
                    stats["singleton helps"] += extra > 0
                    if 8*(cost+left+right) <= ceiling < value:
                        stats["second product wins"] += 1
                    stats["short assignments"] += 1
                    if value <= ceiling:
                        stats["needs slots"] += 1
                        top = pricing(W, a, b, x, y, E, F, l, r, q, g, bill, M)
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
    for y in range(14, 32):
        for t in range(11):
            capacity(y, t)
    print(capacity.cache_info())
    numerical(62, 22)
