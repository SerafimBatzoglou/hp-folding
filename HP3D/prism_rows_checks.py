"""Independent cubic audits of hole refunds, shift averages and mixed joins."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
from math import comb

from fold import score
from odd_slab_checks import lift, adjacent
import prism_rows as alg
import scales
import uniform_checks
from walk_checks import audit, DELTAS

if not __debug__:
    raise RuntimeError('Enable assertions')


def rates():
    tests = 0
    for i in range(111):
        a = F(i, 110)
        for k in range(1, 161):
            c = min(2, k)
            extra = max(0, k//3-1-c)
            assert a*c+a*a*extra >= k*min(2*a/11, a*a/3)
            tests += 1
    print('Rate checks', tests, flush=True)


def count_price():
    """Prove the two-variable inequalities on closed rectangles."""
    p = F('4.54593')
    assert F('3.72')+F('3.591')*F('.23') >= p
    assert F('4.57602')*(1-F('.1'))+F('4.281')*F('.1') >= p
    assert F('.17563262') > F('.668734')*2/11

    def invert(v):
        a, b, c, d = v
        return a, (-5*a+18*b-9*c+2*d)/6, (2*a-9*b+18*c-5*d)/6, d

    def basis(i, u):
        return comb(3, i)*u**i*(1-u)**(3-i)

    for i, k in product(range(4), repeat=2):
        assert invert([basis(i, F(j, 3)) for j in range(4)])[k] == (i == k)

    def price(s, u, j, mixed):
        t = u*(128*p-543+(543-128*F('4.281'))*s)/837
        assert 0 <= t < F('.047') and s >= 2*t
        if mixed:
            slab = F('4.31175')*(1-s)
            strip = F('.064148')*(F('3.6')-F('.375')*(s-t)-F('.56')*t)
            base, weight = slab+strip, F('.61511')
        else:
            base, weight = F('4.57602')*(1-s), F('.668734')
        margin = base+F('4.281')*s+F('.1875')*t-p
        return (margin*(1-s+2*t)**j+weight*(s-2*t)*(1-s-7*t)**j*
                (F(2, 11) if j == 1 else F(1, 3)))

    for a, b, mixed in [(100, 142, False), (142, 230, True)]:
        for j in (1, 2):
            rows = [invert([price(F(3*a+(b-a)*i, 3000), F(k, 3), j, mixed)
                            for k in range(4)]) for i in range(4)]
            low = min(min(invert(v)) for v in zip(*rows))
            assert low > F(49, 10**6)
            print('Bernstein floor in millionths', a, b, j, int(low*10**6))

    for s, ell in [(2112, 516), (2230, 1340)]:
        h, r = 10000, 450
        g = s-r
        assert p-F('3.75')-F('3.906')*s/h+F('.5625')*ell/h > F(1, 10**6)
        flags = ('10'*(r-1)+'1'*(g-r+1)).ljust(h-1, '0')
        word = 'H'+flags.replace('0', 'H').replace('1', 'PPH', ell).replace('1', 'PH')
        assert alg.stats(word) == (h, g, r, ell)
        assert alg.new_class(word) and alg.covered(word)


def words(seed):
    rng = Random(seed)
    for k in range(12, 43):
        for i in range(4):
            gaps = [rng.choice((1, 2, 3, 4, 9, 13)) for _ in range(k+1)]
            if i == 0:
                gaps = [1]*(k+1)
            if i == 1:
                gaps[k//2] = 270
            if i == 2:
                gaps[0] = gaps[-1] = 1
            yield ''.join('P'*j+('H' if i == 3 else 'HH' if i == 0 else
                                  rng.choice(('H', 'HH'))) for j in gaps[:-1])+'P'*gaps[-1], k


def long_tests(alg=alg, credit=lambda k: k//3-1):
    n = 0
    for p, q in product(range(3), repeat=2):
        if abs(p-q) > 1:
            continue
        for s, k in words(427):
            first, last = (0, p+1, 0), (1, q+1, 0)
            patch = alg.long_path(first, last, s)
            got = audit('P'+s+'P', [first]+patch+[last])
            donors = {lift(x, 3, z) for x in (0, 1) for z in (-2, -1)}
            for letter, (x, y, z) in zip(s, patch, strict=True):
                assert x in (0, 1) and -2 <= z <= 0
                assert y > 3 or (not z and y > (p+1 if not x else q+1))
                if letter == 'H':
                    got += sum(adjacent(lift(x, y, z), d) for d in donors)
            assert got >= credit(k)
            n += 1
    print('Long mixed joins', n, flush=True)


def recount(data, side, w, offsets):
    origins = [w-2-b if z % 2 else 1+b for z, b in enumerate(offsets)]
    free = [{x+o for x in a.free} for a, o in zip(data, origins)]
    refunds = 0
    prev = set()
    requests = {}
    for z, (row, o) in enumerate(zip(data, origins)):
        absent = {lift(o+x, int(side > 0)+side*level, z)
                  for level, mask in ((2, row.cuts), (1, row.marks)) for x in mask}
        for x, y, u in absent:
            refunds += sum((x+i, y+j, u+k) in prev for i, j, k in DELTAS)
        prev = absent
        for t, (x, direction, first, extra) in row.requests.items():
            def ok(d):
                return 0 <= z+d < len(data) and {x+o, x+side+o} <= free[z+d]
            amount = first*ok(side*direction)+extra*(ok(-side) and ok(-2*side))
            if amount:
                requests[t] = amount
    return refunds+sum(requests.values()), requests


def sample(rng, n):
    pieces = ['P'*rng.randrange(16)]
    for _ in range(n):
        pieces.append('H'*rng.choice((3, 3, 4, 5, 6, 7, 8, 12, 16, 17, 18, 23, 63)))
        for j in range(rng.choice((0, 0, 1, 2, 3, 11, 12, 15, 29))):
            pieces.append('P'*rng.choice((1, 2, 7, 19)))
            pieces.append(rng.choice(('H', 'HH')))
        pieces.append('P'*rng.randrange(1, 8))
    return ''.join(pieces)


def physical(alg=alg):
    rng = Random(373)
    counts = Counter()
    for trial in range(128):
        w = rng.randrange(24, 54)
        s = sample(rng, 85)
        walk = alg.local(s, w, 4)
        assert audit(s, walk) == score(s, walk)
        assert all(walk[0][2] <= z <= walk[-1][2] for x, y, z in walk)
        counts['walks'] += 1
        for side in (-1, 1):
            data = alg.partition(s[:-100], side, w, 4)
            choice = alg.choose(data, side, w, 4)
            path, routes = alg.face(s, side, data, w, choice)
            assert audit(s[:len(path)], path) == score(s[:len(path)], path)
            counts['faces'] += 1
            _, paid = recount(data, side, w, choice)
            assert paid.keys() == routes.keys()
            kept = {lift(*path[i]) for a in data for t in a.tiles for i in range(t.start, t.end)}
            for row in data:
                for a, b in zip(row.tiles, row.tiles[1:]):
                    if b.start not in routes:
                        continue
                    n = audit(s[a.end:b.start], path[a.end:b.start])
                    for i in range(a.end, b.start):
                        if s[i] == 'H':
                            x, y, z = lift(*path[i])
                            n += sum((x+u, y+v, z+t) in kept for u, v, t in DELTAS)
                    assert n >= paid[b.start]
                    counts['route'+str(routes[b.start])] += 1
                    counts['payments'] += paid[b.start]
            # Compare the selected offsets to all independent shifts.
            small = data[:6]
            chosen = alg.choose(small, side, w, 2)
            got = recount(small, side, w, chosen)[0]
            all_scores = [recount(small, side, w, c)[0] for c in product(range(2), repeat=len(small))]
            assert len(all_scores)*got >= sum(all_scores)
            counts['shifts'] += len(all_scores)
    assert counts['route2'] >= 100 and counts['route1'] >= 100
    print('Cubic audits', dict(counts), flush=True)
    word = sample(rng, 420)
    ids = [i for i, a in enumerate(word) if a == 'H']
    fallback = scales.join(word, ids, 512, lambda v: alg.local(v, 32, 3))
    assert audit(word, fallback) == score(word, fallback) == 0
    for length in (512, 1024, 2048):
        path = scales.join(word, ids, length, lambda v: alg.local(v, 24, 3))
        v = audit(word, path)
        assert score(word, path) == v > 0
        print('Core joins', len(ids), length, v, flush=True)


if __name__ == '__main__':
    rates()
    count_price()
    long_tests()
    physical()
    uniform_checks.small(solver=alg)
    uniform_checks.physical(solver=alg)
