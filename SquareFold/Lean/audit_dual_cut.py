"""Direct comparison of interval capacities and both products at request 82."""
from functools import lru_cache
from audit_mass import fixed, stats
from audit_site_cut import parts
from audit_swing_runs import best, pair_limit
from audit_twins import check, excess, verify


@lru_cache(None)
def capacity(y, t):
    assert y >= 19 and 0 <= t <= 14
    # Enumerate the six drawings at the guaranteed endpoint counts.
    sizes = []
    for start, stop in [(0, 5), (5, 10), (10, 15), (15, y+1)]:
        sizes.append(max([0]+[s for s in range(1, 42)
                              if best(t, s, start, y+1-stop) <= 14]))
    assert sizes[0]+t <= 14 and sizes[3]+t <= 14
    if t >= 10:
        assert max(sizes[1:3]) <= 4 and sum(sizes)+2*t <= 36
        if y >= 20 and t >= 11:
            assert sizes[1] <= 3 and sum(sizes)+2*t <= 35
    return sum(sizes)


@lru_cache(None)
def reprice(a, b, x, y, E, F, l, r, q, g, B, M):
    assert y >= 19 and min(E, F) >= 1 and E <= 41
    d = x-max(g, (q-l+1)//2)
    assert d >= 0
    h = max(i for i in range(29) if i + min(y, i-(x-(q-l+1)//2)) < 29)
    c, k = M, b-y
    if 3*x <= 29:
        if 2*(a//2) >= 31+k or 2*a+x >= 2*(32+k):
            c = min(c, 57-b-y-x)
        elif 2*a+x >= 63+2*k:
            c = min(c, 58-b-y-x)
    sizes = [t for t in range(15) if t+capacity(y, t) >= E-d]
    limit = min(14, max(9, 36-E+d), max(10, 35-E+d) if y >= 20 else 14)
    assert all(t <= limit for t in sizes)
    h = min(h, d+limit)
    bound = -1
    for p in range((E+h-1)//h, E+1):
        if p == 2 and E-x > pair_limit(29, y):
            continue
        for u in range((F+c-1)//c, min(F, p+l+r)+1):
            if p > u+b-(F+1)//2:
                continue
            stats['repacked part counts'] += 1
            z = fixed(E, F, h, c, p, u)
            if 2*(z+p*u) + max(0, a+b-(a-x)*k) <= B:
                bound = max(bound, 8*(B-2*z+p*u))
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
                        top = reprice(a, b, x, y, E, F, l, r, q, g, bill, M)
                        assert value > top, (N, L, a, b, q, edges, l, r, f, g, n, m,
                                             singles, c, d, value, top)
    check(N, L, W, a, b, D, q, I, first, edges, M, bill, refine=refine, parts=parts)


def numerical():
    stats.clear()
    print(82, verify(82, 29, priority=True, demand=True, check=examine),
          dict(stats), reprice.cache_info(), flush=True)


if __name__ == "__main__":
    assert __debug__
    for y in range(19, 42):
        for t in range(15):
            capacity(y, t)
    print(capacity.cache_info())
    numerical()
