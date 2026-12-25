"""Independent cubic geometry, deletion accounting, and rational comparisons."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
from re import finditer

import contour
import cross_slab as alg
from contour_checks import edge_count
from fold import score
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Use assertions')


def reward(m):
    # Value including just the adjacencies inside this run.
    full, extra = divmod(m, 5)
    if extra <= 2:
        return (22*full+1 if full else 0)
    if extra == 3:
        return 22*full+(8 if full else 7)
    return 22*full+15


def bonus(m):
    return 0 if m <= 2 or m == 4 else 2 if m == 3 else -2


def face(k, m):
    """Independent maximum over complete and partial tiles, including tie breaks."""
    t, r = divmod(m, 2*k)
    choices = [(t*(10*k-3)+int(t != 0), t, 0, 0)]
    if r and m > 1:
        holes = 2*k-r
        for outer in {0, min(holes, 2*t+2)}:
            e = holes-outer
            depth = k-int(outer > 0)
            if e and (depth < 2 or e > depth):
                continue
            loss = 8*outer+int(outer > 0)+min(12*e, 10*e+3)
            choices.append(((12*k-3)*(t+1)-loss-m+1, t+1, outer, e))
    best = max(choices)
    assert best == contour.decision(k, m)
    value, count, q, _ = best
    if not count:
        return 0, 0
    return value, (1 if q == 2*count else 0 if q % 2 else -1)


def prices():
    weights = alg.WEIGHTS
    assert weights == (1698, 487, 1830, 1513, 332, 445, 3695)
    assert alg.PRICE == (4490619, 3812095, 1000000)
    assert sum(weights) == 10000
    def total(m):
        ways = [face(k, m) for k in range(2, 8)]
        rates = [f+int(k <= 4)*extra for k, (f, extra) in enumerate(ways, 2)]
        return sum(a*b for a, b in zip(weights, rates+[reward(m)+bonus(m)], strict=True))
    inc = sum(w*(10*k-3)*(840//(2*k)) for k, w in enumerate(weights[:6], 2))
    inc += weights[-1]*22*168
    assert 100*inc >= 840*alg.PRICE[0]
    for m in range(128, 968):
        assert total(m+840)-total(m) == inc
    deficit = [alg.PRICE[0]*(m-1)-100*total(m) for m in range(2, 968)]
    assert max(deficit) == alg.PRICE[1]
    tight = [i+2 for i, t in enumerate(deficit) if t == max(deficit)]
    print('Weighted inequality', len(deficit), 'sizes, period 840, increment', inc,
          'tight at', tight, flush=True)


def geometry():
    stats = Counter()
    rng = Random(104753)
    def check(word, w):
        path = alg.slab(word, w)
        value = audit(word, path)
        assert value == score(word, path)
        assert path[0][2] == min(p[2] for p in path)
        assert path[-1][2] == max(p[2] for p in path)
        runs = [len(run[0]) for run in finditer('H+', word)]
        expected = sum(reward(m)+bonus(m) for m in runs)
        cols = list(alg.columns(word))
        n = len(cols)
        assert sum(m//5+(m % 5 >= 3) for m in runs) == n
        if n:
            # Recount geometric edges of the full and occupied slabs separately.
            used = [j for start, lo, hi in cols for j in range(start, start+hi-lo+1)]
            occupied = [path[j] for j in used]
            assert all(word[j] == 'H' for j in used)
            assert len(set((x, z) for x, y, z in occupied)) == n
            columns = {(x, z) for x, _, z in occupied}
            full = [(x, y, z) for x, z in columns for y in range(-2, 3)]
            surface = 27*n-edge_count(full)
            assert surface <= 41*w+14*(n//w)
            covalent = sum(a+1 == b for a, b in zip(used, used[1:]))
            partial = edge_count(occupied)-covalent
            assert value >= partial >= expected-2-surface
        else:
            assert not expected
        stats['walks'] += 1
        stats['columns'] += n

    for pairs in product(range(1, 11), repeat=2):
        for gap in range(1, 7):
            for w in (1, 2, 3):
                check('PP'+'H'*pairs[0]+'P'*gap+'H'*pairs[1]+'PP', w)
    for i in range(180):
        runs = [rng.randrange(1, 30) for _ in range(rng.randrange(4, 21))]
        check(''.join('P'*rng.choice((1, 2, 3, 7, 16, 41))+'H'*m for m in runs),
              rng.randrange(1, 17))
    for word in ('', 'PP', 'HHHPH', 'PHPPHHHHHPP', 'HHPPHHHHHHHHPPH'):
        path = alg.solve(word)
        assert score(word, path) == audit(word, path)
        stats['portfolio'] += 1
    print('Five layers', dict(stats), flush=True)


def transitions():
    for k in range(2, 5):
        for m in range(2, 100):
            tiles = list(contour.tiles('H'*m, k))
            adj = (int(tiles[0][2] < k)+int(tiles[-1][3] < k)-1) if tiles else 0
            assert face(k, m)[1] == adj
    for n in range(1, 6):
        for ends in product(range(3), repeat=n):
            assert sum(min(a, b) if max(a, b) == 2 else 0
                       for a, b in zip(ends, ends[1:])) >= 2*sum(t-1 for t in ends)-2
    print('End deductions verified', flush=True)


def obstruction():
    """The first 565 inequalities alone allow a point below three quarters."""
    import forced_ratio as fr
    import forced_replay as scalar
    from linked_checks import RATES, sample, SPEC
    y, _ = sample([0]*18+[1, 2, 2, 1, 0, 0]*7+[1, 0, 0, 1]+[0]*136)
    assert y[1:6] == [F(k, 200) for k in (14, 30, 9, 0, 7)]
    y[15] = y[16] = F(3627, 1000)
    box = [(a, a) for a in y[1:6]]
    assert fr.tighten(box) == box
    assert all(lo <= a <= hi for a, (lo, hi) in zip(y[6:], fr.LIMITS, strict=True))
    tab, _ = fr.program(box, contour=True)
    e, x, m, r, v, p, Z, P, V, *_, q, delta = fr.BASIS
    tab.append(2*r-v)
    for a, b, c in RATES:
        tab.append(q-(a*e-(b-200)*(m-v)-c*r)/200)
    tab.extend((r+v-delta-2*V/y[2], 2*v-delta-2*V/y[2]))
    tab.extend(fr.linked_forms(tab, box))
    assert len(tab) == 565
    upper = 5-y[2]/2-3*(y[1]+y[3])/4-(57*y[1]-69*y[3]-12*y[2])/8500
    new = F(4490619*170-3812095*9, 200000000)
    assert y[16] < 3*upper/4 < new
    for j, row in enumerate(tab):
        slack = sum(a*b for a, b in zip(y, row, strict=True))
        assert slack >= 0
        got = scalar.evaluate(y[1:], box, [(j, 10**10)], contour=True, strips=SPEC,
                              consistency=True, coupled=True, linked=True)
        assert got == y[16]-F(371, 500)*upper-slack
    print('Old system', y[16], 'threshold', 3*upper/4, 'new', new, flush=True)


def dual():
    import forced_ratio
    import forced_replay
    from linked_checks import RATES
    spec = ('cross_dual.txt', 75000, RATES)
    slabs = ((alg.PRICE,), 328000, 49200)
    expected = F(2290649752112457, 10880000000000000000)
    for module in (forced_ratio, forced_replay):
        assert module.check(strips=spec, consistency=True, coupled=True, linked=True,
                            slabs=slabs) == expected


if __name__ == '__main__':
    prices()
    geometry()
    transitions()
    obstruction()
    dual()
