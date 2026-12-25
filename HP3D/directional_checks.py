"""Cyclic comparison to the full sheet, independent scalar forms and dual audits."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from random import Random

import coupled_checks
import coupled_profile
import directional as alg
from fold import score
import forced_ratio as fr
import forced_replay
from internal_checks import RATES, SLABS
from linked_checks import sample
from overhang import MIXTURES
from overhang_checks import cycle, EVEN, MIXED
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Use assertions')

PRICES = tuple(row for weights, row in MIXTURES)
SPEC = ('directional_dual.txt', 74250, RATES)
OPTIONS = dict(strips=SPEC, consistency=True, coupled=True, linked=True,
               slabs=SLABS, internal=True, mixtures=PRICES)
SHEET = (*range(289, 379), *range(423, 519), *range(532, 556), *range(566, 582))


def forms(box):
    table, _ = fr.program(box, contour=True, successors=True)
    e, _, m, r, v, _, _, _, V, *_, q, diff = fr.BASIS
    table.append(2*r-v)
    for a, b, c in RATES:
        table.append(q-(a*e-(b-200)*(m-v)-c*r)/200)
    cap = box[1][1]
    if cap:
        table.extend((r+v-diff-2*V/cap, 2*v-diff-2*V/cap))
    else:
        table.extend((v-diff, r-diff))
    table.extend(fr.linked_forms(table, box, successors=True))
    (a, b, div), = SLABS[0]
    table.append(q-(a*(e-m+v)-b*r)/div)
    table.extend(fr.linked_forms(table, box, internal=True, successors=True))
    table.extend(fr.further(box, PRICES))
    assert len(table) == 594
    return table


def matching():
    nodes, edges = coupled_profile.edges()
    adj = {v: [j for i, j in edges if i == v] for v in nodes}
    count = 0
    for loop in coupled_checks.simple_cycles(adj):
        _, g, r, x, v, p2, diff, lam2, _, _ = coupled_checks.totals(loop)
        delta = abs(diff)
        assert 3*delta <= 2*x-p2
        assert delta <= lam2
        assert x+r+delta <= g
        assert 3*delta+2*lam2 <= 2*x+2*v-p2
        count += 1
    print('Matching cycles', count, flush=True)


def compare(n=600):
    rng = Random(157107)
    counts = Counter()
    for i in range(n):
        if i < 2:
            body = cycle((EVEN, MIXED)[i])
        elif i < 5:
            body = [[0]*15, [1]*63, [1]+[2]*22+[1]][i-2]
        else:
            weights = [rng.randint(1, 24), rng.randint(1, 6), rng.randint(2, 11)]
            body = [0, 0]+rng.choices(range(3), weights=weights, k=rng.randrange(24, 140))
        y, _ = sample(body)
        radius = F(0) if i < 5 else F(i % 4, 512)
        box = fr.tighten([(max(0*radius, a-radius), min(F(1), a+radius)) for a in y[1:6]])
        assert all(l <= a <= h for (l, h), a in zip(box, y[1:6], strict=True))
        table = forms(box)
        for j in (*SHEET, *range(587, 594)):
            if table[j] is table[170]:
                continue
            value = sum(a*b for a, b in zip(y, table[j], strict=True))
            assert value >= 0, (body, box, j, value)
            counts['sheet' if j < 587 else 'matching and products'] += 1
        if i < 5 or i % 100 == 0:
            # Use an off-center vector so coordinates that vanish on real words
            # or have linked values do not obscure differences between formulas.
            point = [F(rng.randrange(101), 100) for _ in range(17)]
            x, m, r, v, *_, q, _ = point
            upper = 5-(m-v)/2-3*(r+x+v)/4-(57*(x+v)-69*r-12*(m-v))/8500
            for j in (*SHEET, *range(582, 594)):
                slack = table[j][0]+sum(a*b for a, b in zip(point, table[j][1:], strict=True))
                got = forced_replay.evaluate(point, box, [(j, 10**10)], contour=True, **OPTIONS)
                assert got == q-F(*alg.RATIO)*upper-slack, (i, j, got, slack)
                counts['scalar'] += 1
        counts['cycles'] += 1
    print('Checks', dict(counts), flush=True)


def walks():
    for word in ('', 'PP', 'HH', 'PHP', 'HPHPHH', 'PHPPHHPPH', 'HHPPHPPHHHH'):
        path = alg.solve(word)
        assert score(word, path) == audit(word, path)
    print('Seven short solver walks', flush=True)


def dual(which='both'):
    assert which in ('both', 'ratio', 'replay')
    assert F(*alg.RATIO) == F(SPEC[1], 100000)
    data = Path(__file__).with_name(SPEC[0]).read_bytes()
    assert sha256(data).hexdigest() == '3e5e9741d3a072b9ed2b81c3d7bb9bc4e6625cbc9b3238200509a1eb8dfb1ed8'
    minimum = F(1389895442749355474499853, 7101050712456429568000000000000)
    uses = Counter()
    for line in data.decode().splitlines():
        support = {int(item.split(':')[0]) for item in line.split()[1:]}
        for lo, hi in ((582, 587), (587, 591), (591, 594), (582, 594)):
            uses[lo, hi] += any(lo <= i < hi for i in support)
    assert list(uses.values()) == [2269, 1049, 42027, 42935]
    print('Uses of new rows', uses, flush=True)
    for name, module in (('ratio', fr), ('replay', forced_replay)):
        if which in ('both', name):
            assert module.check(**OPTIONS) == minimum


if __name__ == '__main__':
    import sys
    if len(sys.argv) > 1:
        assert sys.argv[1] == '--dual'
        dual(*sys.argv[2:])
    else:
        matching()
        compare()
        walks()
