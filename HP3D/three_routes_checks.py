
"""Independent walk, offset and rational checks of THREE_ROUTES."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
import sys

from fold import score
from odd_slab_checks import adjacent, lift
import overlap_tube
from prism_rows_checks import sample
import scales
import three_routes as alg
import uniform_checks
from walk_checks import audit, DELTAS

if not __debug__:
    raise RuntimeError('Enable assertions')


def rails():
    tests = 0

    def check(s):
        nonlocal tests
        path = overlap_tube.tube(s, rail=-2)
        assert all(0 <= x <= 1 and y > 0 and -2 <= z <= 0 for x, y, z in path)
        val = audit('P'+s+'P', [(0, 0, -2)]+path+[(1, 0, -2)])
        assert val >= (s.count('H')-3)//2
        tests += 1

    def visit(s):
        if len(s) >= 2:
            check(s)
        if len(s) < 23:
            visit(s+'P')
            if not s.endswith('H'):
                visit(s+'H')
    visit('')
    rng = Random(931)
    for i in range(1800):
        seq = ['P'*rng.choice((1, 2, 4, 11, 3, 1, 2)) for _ in range(rng.randrange(5, 55))]
        if i % 2 == 0:
            seq[rng.randrange(len(seq))] = 'P'*777
        check('H'.join(seq))
    assert tests == 196413+1800
    print('Opposite rail', tests, flush=True)


def patches():
    rng = Random(77711)
    counts = Counter()
    for p, q in product(range(1, 4), repeat=2):
        if abs(p-q) > 1:
            continue
        for k in range(4, 45):
            for index in range(24):
                gaps = [rng.choice((1, 1, 2, 4, 5, 23)) for _ in range(k+1)]
                if index < 8:
                    gaps[0] = gaps[-1] = 1
                if index in (1, 2, 3):
                    gaps[(index-1)*k//2] = 1000
                word = 'P'*gaps[0]
                for t in gaps[1:]:
                    word += ('HH' if index == 0 else 'H' if index == 4
                             else rng.choice(('H', 'HH')))+'P'*t
                for style, ext in ([('pair', (-2, -1))] if k <= 12 else
                                   [('up', (1, 2)), ('down', (-2, -1)), ('center', (-1, 1))]):
                    u = alg.patch(p, q, word, style)
                    val = audit('P'+word+'P', [(0, p-1, 0)]+u+[(1, q-1, 0)])
                    for x, y, z in u:
                        assert x in (0, 1)
                        assert (z in ext and y >= 3) or (not z and y >= (q if x else p))
                    donor = [lift(x, 2, z) for z in ext for x in (0, 1)]
                    beads = [lift(*a) for a, c in zip(u, word, strict=True) if c == 'H']
                    val += sum(adjacent(y, v) for y in beads for v in donor)
                    if style == 'pair':
                        assert val >= 4 and val+sum(adjacent(y, lift(2, 2, -1)) for y in beads) >= 5
                    else:
                        assert val >= (k-3)//2
                    counts[style] += 1
    print('Joins', dict(counts), flush=True)


def recount(data, side, w, offsets, word, nested=False, streaks=False, custom=None):
    """Calculate availability from tile boundaries and actual column heights."""
    free, absent, labels = [], set(), []
    for z, (row, shift) in enumerate(zip(data, offsets, strict=True)):
        x = w-2-shift if z % 2 else 1+shift
        dx = (-1)**z
        occupied = set()
        blocked = {x, x+dx*(row.width-1)}
        last = None
        for tile in row.tiles:
            if last is not None and last.end < tile.start:
                blocked.update((x-dx, x))
                left = x-dx if dx == side else x
                s = word[last.end:tile.start]
                if 'H' in s:
                    p, q = last.depths[-1], tile.depths[0]
                    positive = ((p == 1 and s[1] == 'H') or (q == 1 and s[-2] == 'H')
                                or (p <= 2 and q <= 2 and s == 'P'*(3-p)+'H'+'P'*(3-q)))
                    labels.append((z, left, s, tile.start, positive))
            for d in tile.depths:
                occupied.add(x)
                for y in range(d, 3):
                    absent.add(lift(x, int(side > 0)+side*y, z))
                x += dx
            last = tile
        free.append(occupied-blocked)
    transverse = 0
    for x, y, z in absent:
        for i, j, k in DELTAS:
            if (x+i, y+j, z+k) in absent and j+k-i == 2:
                transverse += 1
    payments = {}
    for z, u, s, key, positive in labels:
        def ok(d, n=2):
            index = z+d*side
            return 0 <= index < len(data) and all(u+i*side in free[index] for i in range(n))
        k = s.count('PH')
        val = min(2, s.count('H'))*ok(1 if positive else -1)
        if custom is not None and k >= 4:
            val = custom(k, positive, 'HH' in s, ok)
            if val:
                payments[key] = val
            continue
        if 4 <= k <= 12 and ok(-1) and ok(-2):
            val += 2+ok(-1, 3)
        if nested and k >= 7 and all(ok(-i) for i in (1, 2, 3, 4)):
            if k <= 12:
                val += (k-5)//2
            else:
                val += (k-5)//2+2+ok(-1, 3)
        elif k >= 13:
            end = 7 if nested else 5
            if (ok(-1) and ok(-2) or all(ok(t) for t in range(1, end))
                    or ok(-1) and all(ok(t) for t in range(1, end-1))):
                val += (k-7)//2
        if streaks and 'HH' in s:
            assert nested
            if positive:
                index = z+side
                if ok(1) and u-side in free[index]:
                    val += 1
            elif ok(-1):
                takes_longer = ((k >= 4 and ok(-2))
                                 or (k >= 13 and all(ok(i) for i in range(1, 6))))
                if not takes_longer:
                    val += 1+ok(-1, 3)
        if val:
            payments[key] = val
    return transverse+sum(payments.values()), payments


def physical(alg=alg, *, nested=False, streaks=False, custom=None):
    counts = Counter()
    rng = Random(10315)
    for trial in range(90):
        w = rng.randrange(21, 44)
        word = sample(rng, 80)
        if trial % 2:
            word = word.replace('PHP', 'PHPHPHPHPHP')
        walk = alg.local(word, w, 3)
        assert audit(word, walk) == score(word, walk)
        assert all(walk[0][2] <= z <= walk[-1][2] for x, y, z in walk)
        counts['walks'] += 1
        for side in (-1, 1):
            data = alg.partition(word[:-100], side, w, 3)
            offsets = alg.choose(data, side, w, 3)
            walk, routes = alg.face(word, side, data, w, offsets)
            assert audit(word[:len(walk)], walk) == score(word[:len(walk)], walk)
            counts['faces'] += 1
            _, payments = recount(data, side, w, offsets, word, nested, streaks, custom)
            if streaks and custom is None:
                _, original = recount(data, side, w, offsets, word, nested)
                counts['extra'] += sum(payments.values())-sum(original.values())
                for key, amount in payments.items():
                    assert amount >= original[key]
                    if amount > original[key]:
                        counts['extra '+routes[key]] += 1
            assert payments.keys() == routes.keys()
            kept = {lift(*walk[i]) for r in data for t in r.tiles for i in range(t.start, t.end)}
            for row in data:
                for a, b in zip(row.tiles, row.tiles[1:]):
                    if b.start not in routes:
                        continue
                    n = audit(word[a.end:b.start], walk[a.end:b.start])
                    for i in range(a.end, b.start):
                        if word[i] == 'H':
                            x, y, z = lift(*walk[i])
                            n += sum((x+u, y+v, z+t) in kept for u, v, t in DELTAS)
                    assert n >= payments[b.start]
                    counts[routes[b.start]] += 1
                    counts['paid'] += payments[b.start]
            small = data[:7 if nested else 6]
            test = alg.choose(small, side, w, 2)
            won = recount(small, side, w, test, word, nested, streaks, custom)[0]
            total = sum(recount(small, side, w, a, word, nested, streaks, custom)[0]
                        for a in product(range(2), repeat=len(small)))
            assert won*2**len(small) >= total
            counts['offsets'] += 2**len(small)
    print('Walks and payments', dict(counts), flush=True)
    assert all(counts[s] for s in ('up', 'down', 'center', 'short', 'pair'))
    assert bool(counts['nested']) == nested
    if custom is not None:
        assert counts['front'] and counts['deep']
    elif streaks:
        assert counts['extra'] > 0 and counts['extra short'] > 0
    ids = [i for i, a in enumerate(word) if a == 'H']
    for size in (512, 1024, 2048):
        path = scales.join(word, ids, size, lambda v: alg.local(v, 24, 3))
        assert audit(word, path) == score(word, path)
        print('Joined cores', size, len(ids), score(word, path), flush=True)


def arithmetic():
    # Tangent to the cut and mark refunds before any rounding.
    u, v = F(3, 16), F(3, 32)
    slope = (F(27, 2)-2*u*u-4*v*v)/3
    assert slope == F(1143, 256)
    for m in range(3, 400):
        n = max(2, (m+2)//3)
        b = int(m == 3)
        d = 3*n-b-m
        cut_pairs, moves, paired = d-1+(m <= 4), b-1+F(d, 2), b-F(1, 2)
        val = F(27, 2)*n+1-8*d-11*b+cut_pairs+2*moves+paired
        val += 2*u*(2*d-u*n)+4*v*(2*moves-v*n)
        offset = val-slope*(m-2)
        assert offset*256 == (787 if m == 3 else 1500 if m == 4 else (1454, 1244, 1349)[m % 3])
        assert offset >= F('3.07421')*(1 if b else F('1.58'))

    # Test the derivative bounds and the endpoint payments.
    j, hi = F('.03'), F('.236')
    a, rate = F('.78'), F('.276')
    for n, d in ((6, 5), (F(9)/F('1.58'), F(2)/F('1.58'))):
        assert 1-n*j/(1-hi+d*j) >= a
        assert n*(1-hi)/(1-hi+d*j)**2 <= 7
    assert 2*a+8*F('.6')**3-10*F('.6')**4 <= 2
    assert (2+4*a+(8*a-1)/3)/12 < 1
    for i in range(501):
        x = a-rate+rate*i/500
        y = (4*x-1)/3
        b = x*x+2*x**4*(1-x)
        pay = rate+x-a
        assert min(x*2/3, (2*x+(2*x+y)*x)/12, (2*x+3*b)/14, b/2) >= pay
    # Linear minimizations after the two choices of J regime.
    p, alpha, r = F('4.53770'), F('4.166'), F('.1875')
    assert F('3.72')+(alpha-F('.69'))*hi >= p
    assert 128*p-543+(543-128*alpha)*hi <= 644*F('.063') and 837 >= 644*F('1.29')
    assert F('3.07421') > 7*hi+2*rate
    w = F('.61511')
    c = r+F('.064148')*(F('.375')-F('.56'))
    assert w*rate < c < 2*w*rate
    assert r < rate and r-2*rate+(rate-r)*F('1.29') < 0
    for s in (0, hi):
        adj = alpha*s+r*j-p
        residual = rate*(s-2*j)
        m = F('4.31175')*(1-s)+F('.064148')*(F('3.6')-F('.375')*(s-j)-F('.56')*j)
        six = F('4.46484')*(1-s)+F('3.07421')*j
        lo = m+w*residual+adj
        high = six+residual+adj-(rate-r)*(F('.063')-F('1.29')*j)
        print('Margins in billionths', s, int(lo*10**9), int(high*10**9))
        assert min(lo, high) > F(57, 10**6)
    for g, r, ell in [(1704, 450, 516), (1826, 450, 1340), (1814, 465, 1430)]:
        flags = ('10'*(r-1)+'1'*(g-r+1)).ljust(9999, '0')
        word = 'H'+flags.replace('0', 'H').replace('1', 'PPH', ell).replace('1', 'PH')
        assert alg.stats(word) == (10000, g, r, ell)
        assert alg.new_class(word)
        assert (p-F('3.75'))*10000-(alpha-F('.375'))*(g+r)+F('.5625')*ell >= F('.01')
    print('Exact prices and thresholds OK', flush=True)


if __name__ == '__main__':
    arithmetic()
    if '--local' in sys.argv:
        rails()
        patches()
    else:
        physical()
        uniform_checks.small(solver=alg)
        uniform_checks.physical(solver=alg)
