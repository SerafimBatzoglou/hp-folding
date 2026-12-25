"""Check internal paired gaps, sheet prices and the unrestricted certificate."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from cross_slab import PRICE
import forced_ratio as fr
import forced_replay
import internal_pair as alg
from linked_checks import RATES, sample
from release_checks import read

if not __debug__:
    raise RuntimeError('Use assertions')

SPEC = ('internal_dual.txt', 74240, RATES)
SLABS = ((PRICE,), 0, 0)


def finite():
    stats = Counter()
    for n in range(1, 11):
        for seq in product(range(3), repeat=n):
            d, reserved, owners, _ = read(seq, 0)
            ends = {i for i in reserved if i+1 not in reserved}
            single = {i for i in ends if seq[i] == 1}
            final = ends & owners.keys()
            exceptions = ends & d
            assert exceptions <= {n-1}
            marks = {i+1 for i in d if i+1 < n and seq[i+1] == 2 and i+1 not in d}
            assert all(owners[i+1] == i for i in marks)
            inside = {i for i in marks if i+1 not in ends}
            charged = set()
            for k in ends-single-exceptions:
                owner = owners[k] if k in owners else k
                assert owner not in inside and owner not in charged
                charged.add(owner)
            assert charged | inside <= set(owners.values())
            assert len(single)+len(exceptions) >= len(ends)-len(owners)+len(marks)-len(final)
            stats.update(words=1, interior=len(inside), terminal=len(marks-inside),
                         strict=int(len(marks) > len(final)))
    print('Direct endpoint enumeration', dict(stats), flush=True)


def compare():
    rng = Random(210536)
    stats = Counter()
    for k in range(768):
        weights = rng.randint(2, 14), rng.randint(1, 6), rng.randint(4, 12)
        body = [0, 0]+rng.choices((0, 1, 2), weights=weights, k=rng.randrange(10, 120))
        if k % 4 == 0:
            body = [0]*rng.randrange(6, 36)+[1]+[2]*rng.randrange(3, 16)+[0, 2, 2, 1]
        y, _ = sample(body)
        radius = F(k % 5, 512)
        box = fr.tighten([(max(F(0), a-radius), min(F(1), a+radius)) for a in y[1:6]])
        table, _ = fr.program(box, contour=True)
        forms = fr.linked_forms(table, box, internal=True)
        for row in forms:
            if row is table[170]:
                continue
            # Q was filled with the full independently computed sheet score.
            slack = sum(a*b for a, b in zip(y, row, strict=True))
            assert slack >= 0, (body, box, slack)
            stats['rows'] += 1
        stats['periods'] += 1
        if k % 12 == 0:
            check_scalar(y, box, forms, 566)
            stats['individual'] += 16
    print('Cyclic comparison', dict(stats), flush=True)


def check_scalar(y, box, forms, start):
    g, ell = y[2]-y[4], y[1]+y[4]
    upper = 5-g/2-3*(y[3]+ell)/4-(57*ell-69*y[3]-12*g)/8500
    for j, row in enumerate(forms, start):
        slack = sum(a*b for a, b in zip(y, row, strict=True))
        got = forced_replay.evaluate(y[1:], box, [(j, 10**10)], contour=True, strips=SPEC,
                                     consistency=True, coupled=True, linked=True,
                                     slabs=SLABS, internal=True)
        assert got == y[16]-F(*alg.RATIO)*upper-slack, j


def obstruction():
    y = [F(a, b) for a, b in zip(
        (1, 96, 157, 38, 20, 77, 15072, 12089, 2558, 2926,
         56677, 0, 0, 0, 342, 35408, 35408, 0),
        (1, *([800]*5), *([800**2]*4), 800**3, 1, 1, 1, 800**2, 10000, 10000, 1),
        strict=True)]
    box = [(a, a) for a in y[1:6]]
    assert box == fr.tighten(box)
    assert all(lo <= a <= hi for a, (lo, hi) in zip(y[6:], fr.LIMITS, strict=True))
    table, _ = fr.program(box, contour=True)
    e, _, m, r, v, _, _, _, V, *_, q, diff = fr.BASIS
    table.append(2*r-v)
    for a, b, c in RATES:
        table.append(q-(a*e-(b-200)*(m-v)-c*r)/200)
    table.extend((r+v-diff-2*V/y[2], 2*v-diff-2*V/y[2]))
    table.extend(fr.linked_forms(table, box))
    a, b, scale = PRICE
    table.append(q-(a*(e-m+v)-b*r)/scale)
    table.extend(fr.linked_forms(table, box, internal=True))
    assert len(table) == 582
    upper = 5-F(137, 1600)-F(3*(38+96+20), 3200)-F(57*116-69*38-12*137, 8500*800)
    values = [sum(a*b for a, b in zip(row, y, strict=True)) for row in table]
    assert min(values[:566]) == 0 and upper == F(953931, 200000)
    assert y[16] < upper*F(*alg.RATIO) < y[16]-values[572]
    check_scalar(y, box, table, 0)
    print('Obstruction', y[16]/upper, 'new lower bound', y[16]-values[572], flush=True)


def walks():
    from fold import score
    from walk_checks import audit
    for word in ('', 'PPPP', 'PHPP', 'HH', 'HHPHH', 'HPHHPPHPHH', 'HHPPHPPHHHH'):
        path = alg.solve(word)
        assert score(word, path) == audit(word, path)
    print('Seven short solver walks', flush=True)


def dual(which='both'):
    from hashlib import sha256
    from pathlib import Path
    assert which in ('both', 'ratio', 'replay')
    assert F(*alg.RATIO) == F(SPEC[1], 100000)
    data = Path(__file__).with_name(SPEC[0]).read_bytes()
    assert sha256(data).hexdigest() == 'f87a67e224ae2a071453c376e63b8c31f01b8bb3668ce1b77974f511ee2aaceb'
    minimum = F(1506871737071454083801, 7724344063033344000000000000)
    uses = Counter()
    any_new = 0
    for line in data.decode().splitlines():
        support = {int(item.split(':')[0]) for item in line.split()[1:]}
        uses.update(support)
        any_new += any(i >= 566 for i in support)
    assert (uses[565], any_new) == (3201, 19823)
    print('Cross slab and internal pair uses', uses[565], any_new, flush=True)
    for name, module in (('ratio', fr), ('replay', forced_replay)):
        if which in ('both', name):
            assert module.check(strips=SPEC, consistency=True, coupled=True, linked=True,
                                slabs=SLABS, internal=True) == minimum


if __name__ == '__main__':
    import sys
    if len(sys.argv) > 1:
        assert sys.argv[1] == '--dual'
        dual(*sys.argv[2:])
    else:
        finite()
        obstruction()
        compare()
        walks()
