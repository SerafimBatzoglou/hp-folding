"""Integer polynomial and independent conditional-mean checks for POSITIVE_RETURNS."""
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

import positive_returns as alg
from positive_paths_checks import compare
import streak_returns
import streak_returns_checks
import uniform_checks
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Enable assertions')

PRICES = ((F('.40192'), F('.6765')), (F('.3718'), F('1.2179')))


def multiply(u, v):
    ans = [0]*(len(u)+len(v)-1)
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            ans[i+j] += a*b
    return ans


def weights(m, lo, hi):
    """Unnormalized polynomial probabilities under a=(lo+hi*z)/(60+60*z)."""
    pair = lo, hi
    triple = tuple(max(0, (4*v-60)//3) for v in pair)
    assert all(not v % 3 for v in pair)
    miss = tuple(60-v for v in pair)
    for i in range(m+1):
        for x in range(1+(i > 0)):
            if i == 0:
                mass = miss
            elif x:
                mass = triple
            else:
                mass = tuple(p-b for p, b in zip(pair, triple))
            for step in range(2, m+1):
                factor = pair if step <= i else miss if step == i+1 else (60, 60)
                mass = multiply(mass, factor)
            yield i, x, mass


def pay(k, plus, hh, i, x, j, y):
    def ok(d, n=2):
        if n == 3:
            assert abs(d) == 1
            return y if d > 0 else x
        return -i <= d <= j
    if k < 4:
        pair = bool(j if plus else i)
        if hh:
            return 2*pair+(y if plus else pair+x)
        return min(2, k)*pair
    return compare(k, plus, hh, ok)


def positive():
    trials = 0
    smallest = None
    for lo, hi in [(0, 15), (15, 30), (30, 39), (39, 48)]:
        samples = [(i, x, j, y, multiply(p, q)) for i, x, p in weights(8, lo, hi)
                   for j, y, q in weights(6, lo, hi)]
        for u in range(15):
            assert sum(m[u] for *_, m in samples) == 60**14*comb(14, u)
        for k, plus, hh in product(range(1, 19), range(2), range(2)):
            lhs = [0]*15
            for i, x, j, y, mass in samples:
                earned = pay(k, plus, hh, i, x, j, y)
                if k >= 4:
                    assert earned == alg.best(k, 2*plus-1, hh, i, x, j, y)[0]
                for u, coefficient in enumerate(mass):
                    lhs[u] += coefficient*earned
            for v, w in PRICES:
                ends = [v*k+w*hh-(10*k+21*hh)*F(48-a, 420) for a in (lo, hi)]
                rhs = multiply(ends, [comb(13, r) for r in range(14)])
                for u in range(15):
                    diff = (F(lhs[u], 60**14)-rhs[u])/comb(14, u)
                    assert diff >= 0, (k, plus, hh, lo, hi, v, u, diff)
                    if smallest is None or diff < smallest:
                        smallest = diff
                    trials += 1
    a = F(4, 5)
    assert a*a/2+a**4*(1-a) == PRICES[0][0]
    assert 2*a+2*F(3, 5)**3 < F(20, 7)
    print('Coefficients', trials, 'least normalized surplus', smallest, flush=True)


def distributions():
    rng = Random(269)
    checks = 0
    for s in range(1, 8):
        for stops in [(1, 2, 8), (1, 3, 4, 6)]:
            m = stops[-1]
            for _ in range(300):
                pairs = [0]+[rng.randint(0, s) for _ in range(m)]
                t = rng.randint(0, pairs[1])
                got = {(i, x): mass for i, x, mass in alg.distribution(
                    s, pairs.__getitem__, lambda: t, stops)}
                correct = {}
                for i in range(m+1):
                    for x in range(1+(i > 0)):
                        length = max(z for z in (0,)+stops if z <= i)
                        q = (s-pairs[1] if not i else t if x else pairs[1]-t)
                        for z in range(2, m+1):
                            q *= pairs[z] if z <= i else s-pairs[z] if z == i+1 else s
                        if q:
                            key = length, x
                            correct[key] = correct.get(key, 0)+q
                assert got == correct and sum(got.values()) == s**m
                checks += 1
    print('Nonuniform distributions', checks, flush=True)


def example():
    runs = [1]*1270+[2, 26]*200+[26]*120+[10]
    word = ''.join('H'*n+('PP' if i < 1150 else 'P') for i, n in enumerate(runs))[:-1]
    assert alg.stats(word) == (10000, 1790, 521, 1150)
    assert alg.streaks(word) == alg.streaks(word[::-1]) == 200
    assert alg.new_class(word) and not streak_returns.new_class(word)
    path = alg.local(word, 47, 7)
    print('Example H count and walk score', word.count('H'), audit(word, path), flush=True)


if __name__ == '__main__':
    positive()
    distributions()
    streak_returns_checks.arithmetic(alg, PRICES)
    example()
    uniform_checks.small(solver=alg)
    uniform_checks.physical(solver=alg)
