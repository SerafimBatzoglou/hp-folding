"""Rational audit of the HH bonuses and the two comparisons."""
from fractions import Fraction as F
from itertools import product
import sys

import nested_routes
import streak_returns as alg
import three_routes_checks
import uniform_checks
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Enable assertions')


def price(k, a, d, double):
    """Enumerate only the relevant outcomes on rows -1 and -2.

    Average all forward availability and the two rows behind -2 directly.
    """
    b = max(0, (4*a-1)/3)
    total = 0
    for i, weight in enumerate((1-a, a-b, b)):
        for j, mass in enumerate((1-a, a)):
            down = bool(i and j)
            near = int(i != 0)
            union = 1 if down else a**(5 if i else 6)
            nested = a*a if down else 0
            c = 2 if double or k >= 2 else 1
            val = c*(a if d == 1 else near)
            if 4 <= k <= 12 and down:
                val += 2+(i == 2)
                if k >= 7:
                    val += ((k-5)//2)*nested
            elif k >= 13:
                val += ((k-7)//2)*union+(3+(i == 2))*nested
            if double:
                if d == 1:
                    val += b
                elif k < 4 or not down:
                    val += i*(1 if k < 13 else 1-union)
            total += weight*mass*val
    return total


def arithmetic(solver=alg, prices=None):
    j, top, cap, rho = F('.0275'), F('.8'), F('.25'), F(3, 16)
    for a, b, c in [(6, 1, 5), (9, F('1.58'), 2)]:
        x = b*(1-cap)
        assert a*j/(x+c*j) <= 1-top and a*x/(x+c*j)**2 <= 7
    trials = 0
    if prices is None:
        prices = [(F('.3724'), F('.431')), (F('.345'), F('.815')), (F('.32'), F('1.16'))]
    for (pp, aa, bb), (v, w) in zip(solver.LINES, prices, strict=True):
        p, alpha, beta = (F(k, 10**6) for k in (pp, aa, bb))
        if solver is alg:
            assert v <= top**2/2+top**6*(1-top)
        assert F('3.07421') >= v+10*cap
        for d, flag in product((-1, 1), (0, 1)) if solver is alg else ():
            for i in range(81):
                a = F(i, 100)
                for k in range(1, 19):
                    q = price(k, a, d, flag)
                    assert q >= v*k+w*flag-(10*k+21*flag)*(top-a)/7, (a, k, d, flag)
                    trials += 1
        # Take an affine combination with skew, cancelling R after the adjustment.
        bounds = []
        for branch in ('mixed', 'six'):
            def residual(s, r, t, f):
                ret = v*(s-r-t)+w*f
                skew = (543*(1-s)+813*r+15*(r-t)-208*f)/128
                if branch == 'six':
                    raw = F('4.46484')*(1-s)+F('3.07421')*t+ret
                else:
                    strip = F('3.6')-F('.375')*(s-r)-F('.56')*r
                    raw = F('4.31175')*(1-s)+F('.064148')*strip+F('.615110')*ret
                target = p-alpha*s-rho*r+beta*f
                return raw-target, skew-target
            def value(s, r, t, f):
                a, b = residual(s, r, t, f)
                return (1-theta)*a+theta*b
            base = residual(0, 0, j, 0)
            hi = residual(0, 1, j, 0)
            a, b = [x-y for x, y in zip(hi, base)]
            theta = -a/(b-a)
            assert 0 < theta < 1
            lo = value(0, 0, j, 0)
            assert value(0, 1, j, 0) == lo <= value(0, 0, j, 1)
            if branch == 'six':
                assert value(0, 0, j+1, 0)-lo >= (1-theta)*10*cap
            else:
                assert value(0, 0, 0, 0) >= lo
            bounds += [lo, value(cap, 0, j, 0)]
        for s in [cap, 2]:
            for r in (0, s/2):
                bounds.append(F('3.72')-F('.69')*(s-r)-F('.725')*r
                              -p+alpha*s+rho*r-beta*r/2)
        assert min(bounds) > 0
        print('Line, least endpoint surplus', pp, min(bounds), flush=True)
    if trials:
        print('Payments', trials, flush=True)


def example():
    runs = [1]*1240+[2, 26]*200+[26]*120+[40]
    word = ''.join('H'*n+('PP' if i<1150 else 'P') for i, n in enumerate(runs))[:-1]
    assert alg.stats(word) == (10000, 1760, 521, 1150)
    assert alg.streaks(word) == alg.streaks(word[::-1]) == 200
    assert alg.new_class(word) and not nested_routes.new_class(word)
    path = alg.local(word, 47, 7)
    print('Example H count and walk score', word.count('H'), audit(word, path), flush=True)


if __name__ == '__main__':
    if '--physical' in sys.argv:
        three_routes_checks.physical(alg, nested=True, streaks=True)
        uniform_checks.small(solver=alg)
        uniform_checks.physical(solver=alg)
    else:
        arithmetic()
        example()
