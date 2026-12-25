"""Exact replays, independent cyclic sheet comparisons and cubic walk audits."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random

import cascade_replay
import contour
import forced_ratio as fr
import forced_replay
import group_strip
import linked_sheet as alg
import skip_strip
from fold import score
from retained_limit import GAPS
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Use assertions')

RATES = ((710, 274, 82), (736, 350, 109), (704, 243, 192), (712, 272, 112),
         *skip_strip.RATES[1:], *group_strip.RATES)
SPEC = ('linked_dual.txt', 74200, RATES)


def scalar_checks(y, box, rows):
    u = 5-(y[2]-y[4])/2-3*(y[3]+y[1]+y[4])/4
    u -= (57*(y[1]+y[4])-69*y[3]-12*(y[2]-y[4]))/8500
    for j, row in enumerate(rows, 532):
        lhs = sum(a*b for a, b in zip(y, row, strict=True))
        got = forced_replay.evaluate(y[1:], box, [(j, 10**10)], contour=True, strips=SPEC,
                                     coupled=True, consistency=True, linked=True)
        assert got == y[16]-F(*alg.RATIO)*u-lhs, (j, lhs, got)


def regression():
    # The feasible point of PAIRED_RUNS. In particular C = 0 is intentional.
    y = [F(a, b) for a, b in zip(
        (1, 30, 56, 18, 2, 24, 1680, 1344, 0, 432, 2016, 0, 0, 0, 96, 435, 435, 0),
        (1, *([129]*5), *([129**2]*4), 129**3, 1, 1, 1, 129**2, 129, 129, 1),
        strict=True)]
    box = [(a, a) for a in y[1:6]]
    table, _ = fr.program(box, contour=True)
    rows = fr.linked_forms(table, box)
    scalar_checks(y, box, rows)
    estimates = [435-129*sum(a*b for a, b in zip(y, row, strict=True)) for row in rows]
    needed = F(3, 4)*F(1233579, 2125)
    assert estimates[0] < 435 < needed < estimates[4] < estimates[1]
    assert estimates[1] == F(56841791927957, 130522984578)
    print('129 H regression', estimates[0], needed, estimates[1], flush=True)


def sample(gs):
    # Cycles cut by a pair of zeros or a single. Reconstruct matching components,
    # and compute the entire signed sheet polynomial, independently of cascade.py.
    h = len(gs)
    assert gs[:2] == [0, 0] or gs[0] == 1
    a, b = (cascade_replay.count(seq) for seq in (gs, gs[::-1]))
    g = sum(k != 0 for k in gs)
    l = sum(k == 2 for k in gs)
    r = sum(k != 0 and not gs[i-1] for i, k in enumerate(gs))
    assert a[:2] == b[:2] and a[1] == g+l-a[0]
    x, m, groups, v = [F(k, h) for k in (a[0], a[1], r, l-a[0])]
    p, lam = [F(a[k]+b[k], 2*h) for k in (2, 16)]
    assert 2*h*lam == a[4]+b[4]-a[2]-b[2]
    f0, f1, s0, s1 = [F(k, h) for k in (a[5], b[5], a[6], b[6])]
    delta = abs(f0-f1)
    data = (h, 22*g+9*(r+l)-4*h, *a, *b)
    sheet = F(3*(20*h-2*g-3*(r+l)), 16*h)+F(cascade_replay.polynomial(data), 16*h**5)
    y = [F(1), x, m, groups, v, p, m*x, m*p, m*lam, p*groups,
         m*f0*f1, m*s0*s1, m*(s0*f1+s1*f0)/2, (m*(x-p))**2,
         (x-p)*max(0, groups-v), F(0), sheet, delta]
    # Bound the slab rows by the exact weighted run rewards on this cycle.
    at = [i for i, k in enumerate(gs) if k]
    if at:
        lengths = [j-i for i, j in zip(at, at[1:]+[h+at[0]], strict=True)]
        reward = [sum(contour.decision(k, n)[0] for n in lengths) for k in range(2, 9)]
        slabs = [F(sum(a*b for a, b in zip(weights, reward, strict=True)), h*sum(weights))
                 for weights in contour.WEIGHTS[1:]]
    else:
        slabs = [F(5)-sum(F(3*u, 2*k) for k, u in enumerate(weights, 2))/sum(weights)
                 for weights in contour.WEIGHTS[1:]]
    return y, slabs


def comparison(gs, radius, scalar=False):
    y, slabs = sample(gs)
    box = fr.tighten([(max(F(0), a-radius), min(F(1), a+radius)) for a in y[1:6]])
    assert all(lo <= a <= hi for a, (lo, hi) in zip(y[1:6], box, strict=True))
    table, _ = fr.program(box, contour=True)
    rows = fr.linked_forms(table, box)
    if scalar:
        scalar_checks(y, box, rows)
    stats = Counter(boxes=1, scalar=33*int(scalar))
    for k, row in enumerate(rows):
        if row is table[170]:
            continue
        limit = y[16] if k < 24 else slabs[(k-24)//3]
        bound = y[16]-sum(a*b for a, b in zip(y, row, strict=True))
        assert bound <= limit, (gs, y, box, k, bound, limit)
        stats['sheet' if k < 24 else 'slab'] += 1
    return stats


def patterns():
    stats = Counter()
    for flags in product(range(3), repeat=7):
        stats.update(comparison([0, 0, *flags], F(0)))
    rng = Random(753103)
    for i in range(512):
        zeros = rng.randint(1, 15)
        options = [0]*zeros+[1]*rng.randint(1, 6)+[2]*rng.randint(1, 12)
        gs = [1]+rng.choices(options, k=rng.randint(10, 160))
        stats.update(comparison(gs, F(i % 5, 512), i % 16 == 0))
    for gaps in (GAPS, GAPS[::-1], [0]*17+[1, 2, 2, 1]+[2]*9+[1],
                 [0, 0, 2, 2, 0, 2, 1, 2, 2, 2, 1]*5, [1]*40, [0]*40):
        for r in (0, 1, 16):
            stats.update(comparison(gaps, F(r, 256), True))
    print('Comparison with independent cyclic counts', dict(stats), flush=True)


def walks():
    from scales import join
    stats = Counter()
    for word in ('', 'PPP', 'H', 'HHPH', 'PHPHPHHP', 'HHHHHHHHH', 'HPHHPPHHHPP'):
        path = alg.solve(word)
        assert audit(word, path) == score(word, path)
        stats['small'] += 1
    for flags in (GAPS*8, [0]*511+[1, 2, 1, 2, 2, 1]*88):
        word = 'PPP'+'H'.join(['']+['P'*(k if k < 2 else 2+i % 7)
                                     for i, k in enumerate(flags)]+[''])+'PP'
        indices = [i for i, k in enumerate(word) if k == 'H']
        local_scores = []
        def checked(body):
            path = alg.block(body, 64, 16)
            # SCALES permits an extra level on each side, clear of the joining rays.
            start, end = path[0], path[-1]
            assert start[2] <= end[2]
            assert all(start[2]-1 <= z <= end[2]+1 for x, y, z in path)
            for point, step in ((start, -1), (end, 1)):
                assert (*point[:2], point[2]+step) not in path
            stats['overhangs'] += any(z < start[2] or z > end[2] for _, _, z in path)
            value = audit(body, path)
            assert value == score(body, path)
            local_scores.append(value)
            stats['cores'] += 1
            return path

        path = join(word, indices, 512, checked)
        value = audit(word, path)
        assert value == score(word, path) and value >= sum(local_scores)
        stats['joined'] += 1
        print('Joined walk', len(indices), local_scores, value, flush=True)
    print('Physical walks', dict(stats), flush=True)


def dual(which='both'):
    from hashlib import sha256
    assert which in ('both', 'ratio', 'replay')
    assert F(*alg.RATIO) == F(SPEC[1], 100000)
    data = Path(__file__).with_name(SPEC[0]).read_bytes()
    assert sha256(data).hexdigest() == '0767485a40991124ebe643193b4cea589d8b025721dda0b9d2e0311570bde112'
    target = F(2195583590457183380608580977841657, 9200302060748761679590431129600000000000)
    uses = Counter()
    for line in data.decode().splitlines():
        support = [int(tok.split(':')[0]) for tok in line.split()[1:]]
        for start, stop in ((532, 556), (556, 565), (532, 565)):
            uses[start, stop] += any(start <= k < stop for k in support)
    assert list(uses.values()) == [11192, 3653, 11803]
    if which != 'replay':
        assert fr.check(strips=SPEC, consistency=True, coupled=True, linked=True) == target
    if which != 'ratio':
        assert forced_replay.check(strips=SPEC, consistency=True, coupled=True, linked=True) == target


if __name__ == '__main__':
    import sys
    if len(sys.argv) > 1:
        assert sys.argv[1] == '--dual'
        dual(*sys.argv[2:])
    else:
        regression()
        walks()
        patterns()
