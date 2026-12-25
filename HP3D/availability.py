"""Exact checks of the availability intervals. See AVAILABILITY.md."""
from fractions import Fraction as F
from functools import cache
import json
from math import lcm
from pathlib import Path
from types import SimpleNamespace

import combined_runs
import positive_returns
import variable_slab

SCALE = lcm(131072, 10**6)
LIMIT = 7800
KEYS = tuple(combined_runs.WEIGHTS)


def certificate(filename='availability_weights.txt'):
    source = Path(__file__).with_name(filename)
    return [json.loads(line) for line in source.read_text().splitlines()]


def unit(x):
    assert int(x*SCALE) == x*SCALE
    return int(x*SCALE)


@cache
def returns(lo, v, w):
    """Exact conditional mean of one join with uniform lower probabilities."""
    s = 3000
    a, b = 3*lo, max(0, 4*lo-1000)
    assert 10**6*(a*a*s**3+2*a**4*(s-a)) >= 2*v*s**5
    for k in range(1, 19):
        for d in (1, -1):
            for double in (0, 1):
                req = (0, d, min(2, k+double), k)
                row = SimpleNamespace(requests={0: req}, doubles=[req]*double)
                mass = positive_returns.payment(row, 0, 1, 0, s,
                                                lambda i, u, n=2: a if n == 2 else b)
                assert 10**6*mass >= (v*k+w*double)*s**14


@cache
def variable(j, m, tail):
    key = KEYS[j]
    if tail:
        k, a, b, c, d = key
        return ((10*k-3)*65536-16*a*a-15*b*b-16*c*c-24*d*d)*(m-2*k+1)*(SCALE//131072)//k
    return variable_slab.decision(key, m)[0]*(SCALE//131072)


def line(row, prices):
    p, alpha, rho, mu, beta, eta = (F(x, 100000) for x in
                                    (prices if len(prices) == 6 else (*prices, 0)))
    lo, hi, items, (ca, cb, cg, cr, ct) = row
    assert min(ca, cb, cg, cr, ct) >= 0
    weight = sum(w for key, w in items)
    assert weight > 0
    # Residual coefficients of G, R, F, the constant per retained run,
    # and m-2, n, q, [m=3], [m<=4].
    g = (alpha-p)*weight-cg
    r = (alpha-p-rho)*weight+cg-cr
    f = cr+ct-beta*weight
    fixed = cr-ct+(mu+eta)*weight
    slope = -p*weight
    column = ((lo-1000)*ca+(1000-hi)*cb)*F(1, 1000)
    short = cuts = strip = 0
    triple = -eta*weight  # Remove the second penalty on runs of exactly three.
    variables = []
    for key, w in items:
        assert isinstance(w, int) and w > 0
        if key == ['skew']:
            slope += w*F(543, 128)
            fixed -= w*F(15, 128)
            r += w*F(828, 128)
            f -= w*F(208, 128)
        elif key == ['strip']:
            slope += w*F('3.6')
            g += w*F('3.225')
            r += w*F('3.04')
            strip += w
        elif key == ['steep']:
            slope += w*F('3.72')
            g += w*F('3.03')
            r += w*F('2.995')
        elif key[0] == 'variable':
            assert len(key) == 2 and 0 <= key[1] < len(KEYS)
            variables.append((key[1], w))
        else:
            label, a, b, v, z = key
            assert label == 'six' and min(a, b, v, z) >= 0
            returns(lo, v, z)
            x, y = F(a, 64), F(b, 64)
            v = F(v, 10**6)
            g += w*v
            f += w*F(z, 10**6)
            column += w*(F(27, 2)-2*x*x-2*y*y-x*y)
            cuts += w*(4*x+y-7+(2+x+4*y)/2)
            triple += w*(-10+2+x+4*y)
            short += w
            fixed -= w*(F(5, 2)+x+4*y+v)
    r += min(0, f)
    assert min(g, r) >= 0, (lo, g, r)
    slope, column, cuts, triple, short, fixed = map(unit, (
        slope, column, cuts, triple, short, fixed))

    def residual(m, tail=False):
        n = max(2, (m+2)//3)
        q = 3*n-m-(m == 3)
        gain = max(0, 84*(m-144), 104*(m-152), 114*(m-160),
                   124*(m-167), 129*(m-174), 134*(m-190))
        return (fixed+slope*(m-2)+column*n+cuts*q+triple*(m == 3)+short*(m <= 4)
                +SCALE*(ca-cb)*min(n, 3)+strip*(SCALE//200)*gain
                +sum(w*variable(j, m, tail) for j, w in variables))

    least, index = min((residual(m), m) for m in range(3, LIMIT+1))
    ends = min(residual(m, True) for m in range(LIMIT+1, LIMIT+4))
    # The increase of floor(c*(m-d)) over three steps is at least floor(3c).
    inc = residual(LIMIT+4, True)-residual(LIMIT+1, True)-sum(w for _, w in variables)
    assert min(least, ends, inc) >= 0, (lo, least, index, ends, inc)
    return (g/weight, r/weight, F(least, SCALE*weight), F(ends, SCALE*weight),
            F(inc, SCALE*weight))


def check(prices_list=None, filename='availability_weights.txt'):
    if not __debug__:
        raise RuntimeError('Enable assertions')
    from availability_gain import LINES
    if prices_list is None:
        prices_list = LINES
    cert = certificate(filename)
    assert len(cert) == 27*len(prices_list)
    print('Prices, minima scaled by 10^9 and rounded down')
    for j, prices in enumerate(prices_list):
        end = 0
        results = []
        for row in cert[27*j:27*j+27]:
            lo, hi = row[:2]
            assert lo == end < hi <= 1000
            end = hi
            results.append(line(row, prices))
        assert end == 1000
        print(prices, [int(min(c)*10**9) for c in zip(*results)])
    print('Intervals and residuals', len(cert), len(cert)*(LIMIT-2))
    print('Return price pairs', returns.cache_info().currsize)


if __name__ == '__main__':
    check()
