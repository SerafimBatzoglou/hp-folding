"""Product checks on exact mixtures measured using the routing masks."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from random import Random

import reservation_bound as alg
import sheet_basis
import shifted_bypass
import window_sheet
from window_sheet_checks import column

# Exact multiplicities of periods in three trial circulations.
MIXES = (
    {'0': 7411863, '2': 864147, '01': 239593, '000101': 79399,
     '0012221': 71364, '001010012221': 22398},
    {'0': 4639781, '2': 651617, '00000002': 173183, '0012222221': 168127,
     '001212121': 109401, '1222222': 71920, '00122212221': 10195, '00122222212221': 2974},
    {'0': 3321153, '01': 267675, '0012221': 227457, '1111222': 177109,
     '2': 157066, '00122211112221': 123189, '111222': 123189, '0012121': 98665},
)


@cache
def physical(period):
    n = len(period)
    assert '1' in period or '00' in period*2 or '22' in period*2
    pad = 2+16//n
    gs = [int(c) if c != '2' else 2+(3*i+5) % 11
          for i, c in enumerate(period*(2*pad+1))]
    z = [0]*780
    for scan, (masks, _) in enumerate(shifted_bypass.masks(gs)):
        for k, bits in enumerate(masks):
            z[column(scan, k)] = sum(bits[n*pad:n*(pad+1)])
    z[0], z[1], z[2] = n, z[24], n-period.count('0')
    z[4] = period.count('2')-z[1]
    s = period.replace('2', '1')*6
    def count(pattern):
        return sum(s.startswith(pattern, i) for i in range(n))
    z[3], z[5], z[6], z[7] = map(count, ('01', '111', '1111', '101'))
    z[23], z[300], z[301] = map(count, ('11011', '11110', '0001'))
    return z


def combine(mix):
    return [sum(x*w for x, w in zip(col, mix.values()))
            for col in zip(*(physical(s) for s in mix))]


def compare(z):
    lower, _ = alg.bound(z, audit=True)
    actual = window_sheet.score(z)
    assert lower <= actual
    return lower, actual


def trials():
    for mix in MIXES:
        z = combine(mix)
        lower, actual = compare(z)
        h = z[0]
        e = alg.parts(z)[1]
        target = Q(3, 4)*sheet_basis.upper(z)/h+Q(1, 100000)
        print('length, matches, error, certified excess, original excess', h, z[4],
              e, lower-target, actual-target, float(lower-target), flush=True)
        assert lower > target and e == 0
    z = combine({**MIXES[1], '010201': 60000})
    h, x, g, r, v = z[:5]
    target = 3*sheet_basis.upper(z)/4
    u0 = 5*h-Q(g, 2)-Q(3*(r+x+v), 4)
    release = 3*u0/4+Q(14, 5)*(Q(51*h, 1000)-x)
    affine = max(release, *sheet_basis.offers(z[:24]+z[300:302]))
    lower, actual = compare(z)
    assert alg.parts(z)[1] == 180000
    assert lower*h < affine < target < actual*h
    print('Obstruction to the weaker score', h, (affine-target)/h,
          float(lower-target/h), float(actual-target/h), flush=True)
    rng = Random(288)
    tests = 0
    for k in range(6):
        for flags in product('012', repeat=k):
            compare(physical(''.join(flags)+'1'))
            tests += 1
    for _ in range(200):
        mix = {''.join(rng.choices('012', k=rng.randrange(6, 31)))+'1':
               rng.randrange(1, 3000) for _ in range(4)}
        compare(combine(mix))
        tests += 1
    print(tests, 'additional individual and pooled comparisons')


if __name__ == '__main__':
    trials()
