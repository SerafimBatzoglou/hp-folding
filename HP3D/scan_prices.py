"""Signed changes in the two artificial lists. See SCAN_PRICES.md."""
from collections import Counter
from fractions import Fraction as Q
from math import prod

import reservation_bound as old
from reservation_bound import side
import reservation_masses as r
import window_sheet


def endpoints(z, tighten=True, refine=None):
    fields, mat = old.model()
    q, error, base, lo, hi = old.parts(z)
    h, _, _, _, v = z[:5]
    t, u = r.scan(z, 0), r.scan(z, 286)
    a = {}
    for j, (l, h1) in fields.items():
        if not tighten:
            lo[j] = 0 if l is None else base[j]+Q(l*v, 2)
            hi[j] = h if h1 is None else base[j]+Q(h1*v, 2)
        lo[j], hi[j] = max(0, lo[j]), min(h, hi[j])
        if None in (l, h1):
            continue
        i = side(j)
        b = t if i == j else u
        raw = sum(b[k]*w for k, w in mat[j])
        width = v
        if refine:
            raw, width = refine(z, j, i, raw)
        lo[j] = max(lo[j], raw-width*(i in r.MINUS))
        hi[j] = min(hi[j], raw+width*(i in r.PLUS))
        a[j] = max(0, raw)
        assert lo[j] <= z[j] <= hi[j]
        assert (z[j] >= a[j] if i in r.PLUS else
                z[j] <= a[j] if i in r.MINUS else z[j] == a[j])
    if not tighten:
        lo[134] = lo[420] = z[1]+v
        lo[137] = lo[423] = Q(z[26]+z[312], 2)
    return a, base, lo, hi


def extra(y, z, base, lo, hi):
    if len(y) < 2:
        return prod(z[j] for j in y)
    if {side(j) for j in y} & {92, 95, 612, 613}:
        return 0
    j, k = y
    if j == k:
        assert side(j) == 57
        return base[j]*(2*z[j]-base[j])
    # Both McCormick lower estimates are affine for fixed masses.
    return max(lo[j]*z[k]+lo[k]*(z[j]-lo[j]),
               hi[j]*z[k]+hi[k]*(z[j]-hi[j]))


def term(c, keys, z, a, base, lo, hi):
    w = [j for j in keys if j in a]
    y = [j for j in keys if j not in a]
    inc = [j for j in w if side(j) in r.PLUS]
    dec = [j for j in w if side(j) in r.MINUS]
    fixed = [j for j in w if side(j) not in r.PLUS | r.MINUS]
    fixed_rate = prod(a[j] for j in fixed)

    def changes(ids, prices):
        return sum((z[j]-a[j])*prod(prices[x] for x in ids[:i]+ids[i+1:])
                   for i, j in enumerate(ids))

    A, B = prod(a[j] for j in inc), prod(a[j] for j in dec)
    if c < 0:
        assert len(inc) <= 1 and not y and len(dec) <= 2
        # Losses only need to be priced against unchanged or reduced factors.
        return fixed_rate*((A+changes(inc, a))*B+A*changes(dec, lo))

    floor = extra(y, z, base, lo, hi)
    gain = changes(inc, a)*prod(lo[j] for j in dec+y)
    loss = changes(dec, a)*A*prod(hi[j] for j in y)
    return fixed_rate*max(0, A*B*floor+gain+loss)


def bound(z, audit=False, tighten=True, refine=None):
    args = endpoints(z, tighten, refine)
    h = z[0]
    total = 0
    rows = Counter()
    for c, keys in window_sheet.terms():
        price = term(c, keys, z, *args)
        if audit:
            assert c*price <= c*prod(z[j] for j in keys), (c, keys, price)
        rows[c < 0, sum(j not in args[0] for j in keys)] += 1
        total += c*price*h**(5-len(keys))
    assert rows == {(True, 0): 34, (False, 0): 72, (False, 1): 200,
                    (False, 2): 36, (False, 3): 4}
    return Q(7, 2)+Q(z[2], h)+Q(total, 8*h**5)


if __name__ == '__main__':
    import pooled_prices
    r.verify(True, True)
    for period in ('001222221', '222021', '010201', '0000200001'):
        z = pooled_prices.profile(tuple(map(int, period)))
        print(period, bound(z, True), window_sheet.score(z))
