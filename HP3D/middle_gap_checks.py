"""Retest all 262 terms and rederive the cubic by direct slot substitution."""
from collections import Counter
from fractions import Fraction as Q
from math import prod
from random import Random

from clearance_overlap_checks import RAW, EXAMPLES
from four_price_checks import MIXES, counts
import middle_gap as alg
import paired_cubic_checks as checks
import window_sheet

if not __debug__:
    raise RuntimeError('Enable assertions')


def mixtures(bands=alg.BANDS):
    left = EXAMPLES[0]
    right = MIXES[1].copy()
    right['0002'] -= 14000
    right['0001'] = 14000
    # Interpolate counts using the actual masses of both mixtures.
    lo, hi = (counts(z) for z in (left, right))
    for band in bands:
        mid = sum(band)/2
        factor = (mid*lo[0]-lo[2])/(hi[2]-lo[2]-mid*(hi[0]-lo[0]))
        assert 0 < factor < 1
        n = round(factor*100)
        result = Counter({key: (100-n)*amt for key, amt in left.items()})
        result.update({key: n*amt for key, amt in right.items()})
        yield band, result


def trials(bands=alg.BANDS):
    selected, near = checks.retained()
    assert near.items() <= RAW.items()
    selected.update(RAW)
    table = {tuple(sorted(ids)): c for c, ids in window_sheet.terms()}
    selected.update({k: table[k] for k in ((44, 355), (69, 330))})
    assert len(selected) == 262 and selected.items() <= table.items()
    assert min(c for k, c in table.items() if k not in selected) > 0
    rng = Random(307)
    for band, mix in mixtures(bands):
        initial = counts(mix)
        tested = 0
        for j in range(101):
            z = initial
            if j:
                word = ''.join(rng.choices('012', k=17))+'1'
                other = counts({word: 1, '121222021' if j % 2 else '102222121': 1})
                z = [a+10*j*b for a, b in zip(initial, other, strict=True)]
            if max(alg.base.conditions(z, band, alg.CUT, alg.CAP)) > 0:
                assert j
                continue
            h, x, g, r, v = z[:5]
            q = alg.point(z, band)
            assert alg.ss.feature(q, alg.CUT) == (*z[:5], *alg.base.observed(z, 0),
                                                  *alg.base.observed(z, 286), z[31], z[317])
            forms = alg.forms(q, band)
            assert len(forms) == 65 and min(forms) >= 0 and forms[-1] == 0
            value = (alg.pure(q, band)+alg.auxiliary(q, z, band))/h**3
            A = checks.price(h, x, g, r, v)/h
            exact = Q(7, 2)+Q(g, h)-A
            vals = [Q(i, h) for i in z]
            exact += sum(Q(c, 8)*prod(vals[k] for k in ids) for ids, c in selected.items())
            assert 0 < value <= exact <= window_sheet.score(z)-A
            tested += 1
        assert tested > 0
        print(band, tested, 'physical mixtures', flush=True)


def compare_rows(band, table, expanded):
    """The checks construct every flow inequality separately. Compare up to positive scale."""
    generated = alg.base.supports(band, table[0], auxiliary=alg.auxiliary,
                                  cut=alg.CUT, cap=alg.CAP, more=alg.ss.MORE)
    for j, (pairs, cost) in enumerate(zip(generated, expanded, strict=True)):
        reference = dict(pairs)
        assert set(reference) == set(cost), (band, j)
        if reference:
            idx = min(reference)
            scale = cost[idx]/reference[idx]
            assert scale > 0 and all(scale*a == cost[k] for k, a in pairs), (band, j)


def verify(tables):
    trials(tuple(tables))
    assertions = []
    for band, table in tables.items():
        subset = checks.expansion(band, table, RAW, cut=alg.CUT, starts=True, clearance=True)
        compare_rows(band, table, subset)
        assertions.extend(subset)
    checks.verify_graph(assertions, four=True, starts=True, clearance=True)


if __name__ == '__main__':
    verify(alg.read())
