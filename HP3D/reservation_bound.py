"""Affine-in-flow lower bound for all 346 products. See RESERVATION_BOUND.md."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import prod

from linked_graph import mirror
import reservation_masses as r
import window_sheet


def side(j):
    return mirror(j) if 310 <= j < 596 or j >= 688 else j


@cache
def model():
    records = r.limits()
    M = r.basis()
    assert all(a[120] == a[406] == (i == 0)-(i == 10) for i, a in enumerate(M))
    return records, {j: [(i, a[j]) for i, a in enumerate(M) if a[j]] for j in records}


def parts(z):
    """Use integer totals. The returned mass vector is doubled in intensity units."""
    fields, B = model()
    q = r.twice(z)
    h, x, g, _, v = z[:5]
    error = Q(r.twice_error(z, q), 2)
    assert 0 <= error <= 4*v
    avg = Q(z[26]+z[312], 2)
    assert avg == x-Q(sum(q[3:9]), 2)
    a, upper, lower = {}, {}, {}
    for j, (lo, hi) in fields.items():
        a[j] = Q(sum(c*q[i] for i, c in B[j]), 2)
        if None not in (lo, hi):
            upper[j] = a[j]+(error if hi else 0)
            lower[j] = a[j]-(error if lo else 0)
        else:
            upper[j] = h if hi is None else a[j]+Q(hi*v, 2)
            lower[j] = 0 if lo is None else a[j]+Q(lo*v, 2)
        assert lower[j] <= z[j] <= upper[j]
    for i in (134, 420):
        lower[i] = x+v
    for i in (137, 423):
        lower[i] = avg
    return q, error, a, lower, upper


def estimate(c, indices, z, a, L, U):
    fields = model()[0]
    w = [i for i in indices if None not in fields[i]]
    y = [i for i in indices if None in fields[i]]
    prod0 = prod(U[i] for i in w)
    prod1 = sum((U[j]-z[j])*prod(U[i] for i in w[:k]+w[k+1:])
                for k, j in enumerate(w))
    if c < 0:
        assert not y
        prod2 = 0
        for k, j in enumerate(w):
            for m, i in enumerate(w[:k]):
                rest = prod(U[l] for l in w[:m]+w[m+1:k]+w[k+1:])
                prod2 += Q(rest*((U[j]-L[j])*(U[i]-z[i])+(U[i]-L[i])*(U[j]-z[j])), 2)
        return 'negative', prod0-prod1+prod2
    if not y:
        return 'controlled', prod0-prod1
    if len(y) == 1:
        j, = y
        return 'one', z[j]*prod0-U[j]*prod1
    if {side(j) for j in y} & {92, 95, 612, 613}:
        return 'omit', 0
    j, k = y
    if j == k:
        assert side(j) == 57
        return 'square', a[j]*(2*z[j]-a[j])*prod0-U[j]**2*prod1
    if {side(j), side(k)} == {88, 89}:
        base = U[j]*z[k]+U[k]*z[j]-U[j]*U[k]
        return 'two upper', base*prod0-U[j]*U[k]*prod1
    if side(k) in {122, 123, 603, 609}:
        j, k = k, j
    assert side(j) in {122, 123, 603, 609}
    # A signed lower price for 601 can be worse than zero in this role.
    floor = L[k] if side(k) in {134, 137} else 0
    base = L[j]*z[k]+floor*(z[j]-L[j])
    return 'two lower', base*prod0-U[j]*U[k]*prod1


def bound(z, audit=False):
    _, _, a, L, U = parts(z)
    h = z[0]
    value = 0
    histogram = Counter()
    for c, js in window_sheet.terms():
        kind, v = estimate(c, js, z, a, L, U)
        histogram[kind] += 1
        if audit:
            assert c*v <= c*prod(z[j] for j in js), (c, js, v)
        value += c*v*h**(5-len(js))
    return Q(7, 2)+Q(z[2], h)+Q(value, 8*h**5), histogram


if __name__ == '__main__':
    import pooled_prices
    r.verify(True)
    z = pooled_prices.profile((0, 0, 0, 0, 2, 0, 0, 0, 0, 1))
    score, rows = bound(z, audit=True)
    print(rows)
    print('example', score, window_sheet.score(z))
