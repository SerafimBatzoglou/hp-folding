"""Expand the shorter shift polynomial and independently verify its supports."""
from fractions import Fraction as Q
from math import prod
from random import Random

import joint_clearance_checks as source
import middle_gap_checks as middle
import paired_cubic_checks as checks
import short_shift as alg
import six_payment_checks as reference
from slot_cubic_checks import combine, price
import window_sheet

if not __debug__:
    raise RuntimeError('Enable assertions')


def joint(band, off, z, fs, a, b, c, C):
    h, x, g, r, v = fs[:5]
    n, u, j, I, d, S, y, p = a
    m, w, k, J, e, T, yy, pp = b
    psi, data = alg.jc.tables()[band]
    amounts = (e+yy, w+k-J, J-w, e+yy, k, w+k-J, J-k, J-w, m-J)
    rev = 286-off
    value = source.Poly()
    for ix, (mass, coeff, factor) in enumerate(zip(amounts, psi, source.sources(off, band), strict=True)):
        t = int(ix >= 3)
        actual = sum((val*z(l) for (l,), val in factor.items()), source.Poly())
        bound = combine(coeff, [h, x, g, r, v, *a[:6], c])
        A = h-(g+v)-(2-t)*(r-S)+c
        D = h-x-J-(3-t)*(m+v-w)
        correction = z(rev+122+t)-z(0)+z(1)+z(rev+42)+(3-t)*(z(rev+29)+z(4)-z(rev+61))
        weights = data[t][1]
        value += mass*(actual*combine(weights, (h, A, r, x+v, D))+weights[4]*bound*correction)
    return value


def added(band, off, z, fs, a, b, c, C):
    h, x, g, r, v = fs[:5]
    n, u, j, I, d, S, y, p = a
    m, w, k, J, e, T, yy, pp = b
    lo, hi = band
    t, alpha, guard = ((Q(1, 8), Q(1, 10), Q(7, 50)) if lo < Q(41, 200)
                       else (Q(1, 5), Q(3, 20), Q(1, 4)))
    def tangent(s, a0):
        return 2*s*a0-a0*a0*h
    def inner(p0, n0):
        return tangent(p0+Q(1, 2)*n0, t)-Q(271, 4000)*n0
    val = Q(1, 2)*m*(C*inner(p, n)+c*inner(pp, m))
    diff = m+v-r+T
    lower = tangent(g-m-C+Q(1, 2)*diff, max(Q(13, 100), lo-Q(7, 50)))
    lower -= Q(1, 4)*(Q(271, 1000)*(m+v)+min(hi, Q(1, 2))*(r-T))
    val += Q(3, 8)*(d+y)*(n*lower+C*tangent(p, alpha))
    val += Q(5, 4)*(n-I)*z(374-off)*(h-g-v-3*(r-S))
    target = 600 if off else 692
    cost = 3*h-Q(1, 2)*(9*x+n+m)+tangent(x, guard)
    val += cost*((j-d)*z(target)+d*z(target+1)-(u+j-I)*z(target))
    return val+joint(band, off, z, fs, a, b, c, C)


def audit(tables):
    constraints = []
    for band, table in tables.items():
        subset = checks.expansion(band, table, source.RAW, cut=Q(0), starts=True,
                                  clearance=True, parent=alg.parent(band), replacement=added)
        generated = alg.base.supports(band, table[0], auxiliary=alg.auxiliary, cut=Q(0),
                                       cap=Q(1, 20), more=(31,))
        for ix, (row, cost) in enumerate(zip(generated, subset, strict=True)):
            right = dict(row)
            assert right.keys() == cost.keys(), (band, ix)
            if cost:
                idx = min(cost)
                scale = cost[idx]/right[idx]
                assert scale > 0 and all(cost[j] == scale*v for j, v in row), (band, ix)
        constraints.extend(subset)
    checks.verify_graph(constraints, four=True, starts=True, clearance=True,
                        extra=(88, 122, 123, 600, 601))


def trials(bands):
    old, extra = reference.selection()
    short = {k: a for k, a in extra.items() if any(j in k for j in
             (87, 373, 598, 599, 690, 691)) or (51 in k or 337 in k) and (57 in k or 343 in k)}
    assert len(short) == 22 and len(old | short) == 284
    rng = Random(313)
    for band, mix in middle.mixtures(bands):
        initial = middle.counts(mix)
        tested = 0
        for i in range(101):
            z = initial
            if i:
                word = ''.join(rng.choices('012', k=17))+'1'
                perturb = middle.counts({word: 1, '1221': 1, '122222221': 1})
                z = [a+4*b for a, b in zip(initial, perturb, strict=True)]
            if max(alg.base.conditions(z, band, 0, Q(1, 20))) > 0:
                assert i
                continue
            q = alg.mg.point(z, band)
            assert min(alg.mg.forms(q, band)) >= 0 and alg.mg.forms(q, band)[-1] == 0
            h = z[0]
            lower = (alg.pure(q, band)+alg.auxiliary(q, z, band))/h**3
            A = price(*z[:5])/h
            vals = [Q(k, h) for k in z]
            exact = Q(7, 2)+vals[2]-A
            exact += sum(Q(c, 8)*prod(vals[j] for j in ids) for ids, c in (old | short).items())
            assert 0 < lower <= exact <= window_sheet.score(z)-A
            tested += 1
        assert tested
        print(band, tested, 'physical mixtures and 284 terms', flush=True)


if __name__ == '__main__':
    tables = alg.mg.read(alg.FILE, alg.BANDS)
    trials(tuple(tables))
    audit(tables)
