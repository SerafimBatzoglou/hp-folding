"""Test the signed bounds against individual physical products on periodic mixtures."""
from fractions import Fraction as Q
from itertools import product
from random import Random

import pooled_prices
import reservation_masses as r
from reservation_bound_checks import MIXES, physical
import scan_prices as alg
import sheet_basis
import window_sheet

BAD = {'0': 511986, '01': 9725, '00000002': 8077, '1222222': 27826,
       '0022121': 14941, '2122001': 14941}
REPAIRED = {**MIXES[1], '010201': 60000}
CASES = (*MIXES, REPAIRED, BAD)


def counts(mix):
    z = [0]*780
    for period, n in mix.items():
        a = physical(period).copy()
        if '1' in period:
            i = period.index('1')+1
            gs = tuple(map(int, period[i:]+period[:i]))
            lengths = [len(w) for w in ''.join('0' if k == 0 else '1' for k in gs).split('1') if w]
            a[8] = sum(t == 1 and lengths[j-1] >= 2 for j, t in enumerate(lengths))
            b = pooled_prices.profile(gs)
            assert a[:9] == b[:9] and a[23] == b[23] and a[300:302] == b[300:302]
            assert all(a[j] == b[j] for j in r.limits())
        else:
            assert period in ('0', '2', '00000002')
        for i, x in enumerate(a):
            z[i] += n*x
    return z


def check(z, fn=alg.bound):
    sheet = window_sheet.score(z)
    lower = tuple(fn(z, audit=True, tighten=t) for t in (False, True))
    assert all(value <= sheet for value in lower)
    return (*lower, sheet)


def comparison(z, fn=alg.bound):
    h, x, g, group, v = z[:5]
    target = 3*sheet_basis.upper(z)/4
    raw = 5*h-Q(g, 2)-Q(3*(group+x+v), 4)
    extra = 3*raw/4+Q(14, 5)*(Q(51*h, 1000)-x)
    lines = [extra, *sheet_basis.offers(z[:24]+z[300:302])]
    assert len(lines) == 32
    return ((max(lines)-target)/h,
            *(s-target/h-pooled_prices.EPS for s in check(z, fn)))


def explore(fn=alg.bound, seed=289):
    rng = Random(seed)
    tests = 0
    for k in range(6):
        for flags in product('012', repeat=k):
            check(counts({''.join(flags)+'1': 1}), fn)
            tests += 1
    for _ in range(200):
        mix = {''.join(rng.choices('012', k=rng.randrange(6, 31)))+'1':
               rng.randrange(1, 3000) for _ in range(4)}
        check(counts(mix), fn)
        tests += 1
    print(tests, 'periods and pooled comparisons in both modes')


def trials():
    for i, mix in enumerate(CASES):
        z = counts(mix)
        affine, weak, strong, actual = comparison(z)
        print(z[0], z[4], affine, float(weak), float(strong), float(actual), flush=True)
        if i < 4:
            assert min(weak, strong)*1000000 > [737, 1030, 55, 12059][i]
        else:
            assert affine == -Q(39811, 816117640)
            assert max(weak, strong) < -Q(184, 100000) and actual > Q(1, 100)
    explore()


if __name__ == '__main__':
    trials()
