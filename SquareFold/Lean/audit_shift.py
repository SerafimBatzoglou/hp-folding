"""Independent numerical replay at 93 and 96 with all short counts and both products."""
from functools import lru_cache
from audit_mass import fixed, stats
from audit_site_cut import parts
from audit_swing_runs import best, pair_limit
from audit_twins import check, excess, verify


@lru_cache(None)
def capacity(y, t):
    assert y >= 22 and 0 <= t <= 16
    j = 12 if y >= 23 else 11
    sizes = []
    for start, stop in [(0, 6), (6, j), (j, 17), (17, y+1)]:
        sizes.append(max([0]+[s for s in range(1, 49)
                              if best(t, s, start, y+1-stop) <= 16]))
    assert sizes[0]+t <= 16 and sizes[3]+t <= 16
    if t >= 11:
        assert sum(sizes)+2*t <= 42
    if t >= 12:
        assert sum(sizes)+2*t <= (40 if y >= 23 else 41)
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
        if W == 34 and 2*((W+k+3)//2)+2*x-q+l < a:
            c = min(c, top)
            stats["shift applies"] += 1
        elif 2*(a//2) >= W+k+2 or 2*a+x >= 2*(W+k+3):
            c = min(c, top+1)
        elif 2*a+x >= 2*(W+k)+5:
            c = min(c, top+2)
    if y >= 22:
        sizes = [t for t in range(17) if t+capacity(y, t) >= E-d]
        limit = min(16, max(10, 42-E+d), max(11, (40 if y >= 23 else 41)-E+d))
        assert all(t <= limit for t in sizes)
        h = min(h, d+limit)
    if min(h, c) <= 0:
        return -1
    bound = -1
    for p in range((E+h-1)//h, E+1):
        if p == 2 and W <= 2*y and E-d > pair_limit(W, y):
            continue
        for u in range((F+c-1)//c, min(F, p+l+r)+1):
            if p > u+b-(F+1)//2:
                continue
            stats['repacked part counts'] += 1
            z = fixed(E, F, h, c, p, u)
            if 2*(z+p*u) + max(0, a+b-(a-x)*k) <= B:
                bound = max(bound, 8*(B-2*z+min(p, q-g)*u))
    return bound


def examine(N, L, W, a, b, D, q, I, first, edges, M, bill):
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
    for y in range(22, 49):
        for t in range(17):
            capacity(y, t)
    print(capacity.cache_info())
    numerical(93, 33)
    numerical(96, 34)
