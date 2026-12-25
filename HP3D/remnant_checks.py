"""Check omitted edges, geometry, mixtures and finite thresholds independently."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import lcm, isqrt
from random import Random

import remnant
import shelf
from patterns import adj
from shelf_checks import counts
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Use assertions')

RATES = ((281, 64, 35153, 8000), (7147, 1600, 23191, 4000),
         (36541, 8000, 32271, 4000), (36577, 8000, 32741, 4000),
         (1159, 250, 533, 50), (74663, 16000, 191121, 16000),
         (37689, 8000, 115021, 8000))

# Positive percentage, group percentage, mixture number, first H count.
TABLE = ((12, 1, 5, 5800), (13, 1, 5, 7800), (14, 1, 6, 11200),
         (15, 1, 7, 17100), (16, 1, 7, 29100), (17, 1, 7, 62600),
         (18, 1, 7, 242000), (12, 2, 4, 12800), (13, 2, 4, 21900),
         (14, 2, 4, 47600), (15, 2, 5, 175000), (12, 3, 4, 41700),
         (13, 3, 4, 140000), (11, 4, 2, 76700), (12, 4, 2, 887000),
         (10, 5, 1, 91400), (9, 6, 1, 87000))


def verify_rates():
    size = 16+2*lcm(*range(2, 9))
    penalty = {}
    changed = 0
    for k in range(2, 9):
        c = F(6)-F(3, 2*k)
        costs = []
        for m in range(1, size):
            start = m//(2*k)*2*k
            b = m-start
            saved = sum(j >= start for j in range(max(1, start), m))
            loss = c*b-saved
            include = False
            if b >= k:
                full = {(x, y, 0) for x in (0, 1) for y in range(1, k+1)}
                holes = full-set(shelf.patch(0, 0, 1, 1, k, b))
                holes_cost = sum(12-c for _ in holes)-sum(
                    adj(x, y) for x, y in combinations(holes, 2))
                if holes_cost < loss:
                    include, loss = True, holes_cost
            assert remnant.decision(k, m) == (loss*2*k, include)
            changed += include != shelf.residue(k, b)[1]
            costs.append(loss-c)
        penalty[k] = costs
    for weights, (x, y, u, v) in zip(remnant.WEIGHTS, RATES):
        a, b = F(x, y), F(u, v)
        assert remnant.rates(weights) == (a, b)
        total = [sum(n*c for n, c in zip(weights, row))/sum(weights)
                 for row in zip(*penalty.values())]
        assert total[:2] == [0, a] and max(total) == b
    assert changed
    print('Run lengths and depths', (size-1)*7, 'changed choices', changed, flush=True)


def thresholds():
    for g, r, i, h in TABLE:
        x, y, u, v = RATES[i-1]
        weights = remnant.WEIGHTS[i-1]
        a, b = F(x, y), F(u, v)
        margin = a*(100-g)-b*r-F(3, 16)*(2000-2*g-3*r)
        assert margin > 0 and sum(weights) == 1000
        spare = 10*margin*h+1500-1000*(a+b)
        for k, n in enumerate(weights, 2):
            rad = F(2*h, k)+2+F(h*r, 50)
            upper = isqrt(10**6*rad.numerator//rad.denominator)+1
            assert F(upper, 1000)**2 > rad
            spare -= n*(30*k-7+(6*k-1)*(3+F(upper, 1000)))
        assert spare > 0, (g, r, spare)
    print('Finite families', len(TABLE), flush=True)


def verify_geometry():
    rng = Random(7401)
    stats = Counter()
    for trial in range(115):
        word = ''.join('P'*rng.randrange(1, 16)+'H'*rng.randrange(1, 41)
                       for _ in range(trial % 36))+'PPPP'
        (h, g, r, _), runs = counts(word)
        scores = []
        for k in range(2, 9):
            w = shelf.width(h, r, k)
            path = remnant.slab(word, k)
            value = audit(word, path)
            scores.append(value)
            tiles = list(remnant.tiles(word, k))
            indices = {i for l, u in tiles for i in range(l, u)}
            credits = [i for i in range(1, len(word)) if word[i-1:i+1] == 'HH'
                       and (i-1 not in indices or i not in indices)]
            for i in credits:
                assert adj(path[i], path[i-1])
            assert len(credits) == sum(max(0, m % (2*k)-int(m < 2*k))
                                       for m in runs if not remnant.decision(k, m)[1])
            loss = sum(remnant.decision(k, m)[0] for m in runs)
            levels = -(-(h+k*(r+1))//(4*k*w))
            boundary = (6*k-1)*(levels+2*w)+30*k-7
            assert 2*k*(value+h-1-g+boundary) >= (12*k-3)*h-loss
            local = remnant.slab(word, k, True)
            audit(word, local)
            assert min(p[2] for p in local) == local[0][2]
            assert max(p[2] for p in local) == local[-1][2]
            stats.update(walks=2, recovered=len(credits))
        for weights in remnant.WEIGHTS:
            bound = remnant.lower(h, g, r, weights, runs.count(2))
            assert max(scores) >= bound
    print('Slab audit', dict(stats), flush=True)


if __name__ == '__main__':
    verify_rates()
    thresholds()
    verify_geometry()
