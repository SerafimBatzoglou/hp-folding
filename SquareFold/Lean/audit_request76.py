"""Independent requests 67, 76, 87 and 90 check using actual totals and part sizes.

Enumerate each possible largest part on both arms. For fixed largest
parts, concentrate each remaining list with the implied uniform cap.
The proof's three-column comparison and numerical minimization are
not used by this script.
"""
from functools import lru_cache, partial
from audit_mass import fixed, packed, stats
from audit_request62 import examine
from audit_run_budget import verify
from audit_swing_runs import pair_limit


def options(total, parts, h, pair):
    for t in range(1, min(h, total-parts+1)+1):
        cap = min(t, pair-t)
        if parts-1 <= total-t <= (parts-1)*cap:
            yield (t,)+packed(total-t, cap, parts-1)


@lru_cache(None)
def price(W, a, b, x, y, E, F, l, r, q, g, B, M):
    assert W in (24, 27, 31, 32) and min(E, F) >= 0
    if not E or not F:
        return 8*B
    d = x-max(g, (q-l+1)//2)
    if d < 0:
        return -1
    h = max(i for i in range(W) if i + min(y, i-(x-(q-l+1)//2)) < W)
    if W == 24:
        for n, size, cap in ((14, 31, 10), (15, 29, 7), (16, 28, 7)):
            if y == n and a >= size:
                stats[f"{n} peak at {size}"] += h > d+cap
                h = min(h, d+cap)
    if W == 27 and y == 18 and a >= 33:
        stats["18 peak"] += h > d+9
        h = min(h, d+9)
    if W == 27 and y == 17 and a >= 34:
        stats["17 peak"] += h > d+11
        h = min(h, d+11)
    if W == 31:
        for n, size, cap in ((19, 39, 14), (20, 38, 13), (20, 39, 11), (21, 37, 10)):
            if y == n and a >= size:
                stats[f"{n} peak at {size}"] += h > d+cap
                h = min(h, d+cap)
    if W == 32:
        for n, size, cap in ((19, 41, 12), (20, 40, 11), (21, 39, 9), (22, 38, 9), (22, 40, 8)):
            if y == n and a >= size:
                stats[f"{n} peak at {size}"] += h > d+cap
                h = min(h, d+cap)
    c, k = M, b-y
    if W == 24 and y == 16 and b == 17 and a >= 30:
        c = min(c, 9)
    if W == 32 and y == b == 22 and a >= 39:
        c = min(c, 12)
    if 3*x <= W:
        top = 2*(W-1)-b-y-x
        n = next(i for i in range(W) if 6*i >= 3*W+k+1)
        if 2*n + 2*x-q+l < a:
            c = min(c, top)
        elif 2*n <= a:
            c = min(c, top+1)
    if min(h, c) <= 0:
        return -1
    T = d+pair_limit(W, y) if W <= 2*y else 2*h
    U = 2*c
    if W == 24:
        if y == 16 and b == 17 and a >= 29 and c <= 11:
            U = 15
        if y == 15 and b == 18 and a >= 30 and c <= 10:
            U = 18
    if W == 27 and y == 18 and b == 19 and a >= 34 and c <= 11:
        U = 19
    if W == 31 and ((y == 20 and b == 23 and a >= 39 and c <= 14) or
                    (y == 21 and b == 22 and a >= 38 and c <= 13)):
        U = 23
    if W == 32:
        if y == b == 22 and a >= 39:
            U = 20
        if c <= 14 and ((y == 21 and b == 23 and a >= 39) or
                        (y == 20 and b == 24 and a >= 41)):
            U = 24
    delta = a+b-(a-x)*k
    bound = -1
    for p in range((E+h-1)//h, E+1):
        if W == 24 and p == 3 and y >= 15 and E-d > (18 if y == 15 else 17):
            stats["three X groups"] += 1
            continue
        if W == 32 and p == 3 and y >= 20 and E-d > (25 if y == 20 else 24):
            stats["three X groups"] += 1
            continue
        for u in range((F+c-1)//c, min(F, p+l+r)+1):
            if p > u+b-(F+1)//2 or 2*(fixed(E, F, h, c, p, u)+p*u)+max(0, delta) > B:
                continue
            for xs in options(E, p, h, T):
                if U < 2*c:
                    stats["pair tests"] += 1
                for ys in options(F, u, c, U):
                    stats["explicit partitions"] += 1
                    z = sum(min(i, j) for i in xs for j in ys)
                    if 2*(z+p*u)+max(0, delta) > B:
                        continue
                    if 2*((q-x)*r-q+z-p*u)+delta > B:
                        continue
                    bound = max(bound, 8*(B-2*z+min(p, q-g)*u))
    return bound


def compare_loss(W, a, b, x, y, E, F, l, r, q, g, B, M):
    bound = price(W, a, b, x, y, E, F, l, r, q, g, B, M)
    if W in (24, 32) and g:
        relaxed = price(W, a, b, x, y, E, F, l, r, q, 0, B, M)
        assert bound <= relaxed
        stats["common loss comparisons"] += 1
        stats["strict relaxations"] += bound < relaxed
    return bound


if __name__ == "__main__":
    assert __debug__
    for n, w in [(67, 24), (76, 27), (87, 31), (90, 32)]:
        stats.clear()
        price.cache_clear()
        print(n, verify(n, w, priority=True, demand=True, check=partial(examine, pricing=compare_loss)))
        print(dict(stats), price.cache_info(), flush=True)
