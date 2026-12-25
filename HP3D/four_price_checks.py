"""Audit the 246 products on physical mixtures and rebuild the four-price certificates."""
from fractions import Fraction as Q
from math import prod
from random import Random

import four_prices as fp
from long_cubic_checks import counts
import paired_cubic_checks as checks
import window_sheet

if not __debug__:
    raise RuntimeError('Enable assertions')

MIXES = (
    {'0': 515000, '00101': 2500, '000022221': 52500},
    {'0': 19475, '0002': 48575, '001': 211300, '000022221': 16925},
    {'0002': 48100, '00101': 130200, '000022221': 17400},
    {'0002': 37287, '00101': 135284, '000022221': 16858, '0022': 5678},
)


def trials():
    selected, near = checks.retained()
    raw = {tuple(sorted(ids)): c for c, ids in window_sheet.terms()}
    for key in ((44, 355), (69, 330)):
        assert key not in selected and raw[key] == 10
        selected[key] = 10
    assert len(selected) == 246
    rng = Random(304)
    for mix in MIXES:
        initial = counts(mix)
        tested = 0
        for j in range(61):
            z = initial
            if j:
                word = ''.join(rng.choices('012', k=14))+'1'
                other = counts({word: 1, '122021' if j % 2 else '120221': 2})
                z = [a+j*b for a, b in zip(initial, other)]
            h, x, g, r, v = z[:5]
            band = next(b for b in fp.BANDS if b[0]*h <= g <= b[1]*h)
            cut = fp.CUTS[band]
            if max(fp.base.conditions(z, band, cut, fp.CAP)) > 0:
                assert j
                continue
            q = fp.point(z, band)
            assert fp.feature(q, cut) == (*z[:5], *fp.base.observed(z, 0), *fp.base.observed(z, 286))
            forms = fp.forms(q, band, cut)
            assert min(forms) >= 0 and forms[-1] == 0
            assert min(fp.local(z, 0)+fp.local(z, 286)) >= 0
            a = checks.price(h, x, g, r, v)/h
            exact = Q(7, 2)+Q(g, h)-a
            vals = [Q(i, h) for i in z]
            exact += sum(Q(c, 8)*prod(vals[k] for k in ids) for ids, c in selected.items())
            lower = (fp.pure(q, band)+fp.auxiliary(q, z, band))/h**3
            assert 0 < lower <= exact <= window_sheet.score(z)-a
            tested += 1
        print(tested, 'mixtures from', mix, flush=True)
    return near


if __name__ == '__main__':
    near = trials()
    assertions = []
    for band, table in fp.read().items():
        assertions.extend(checks.expansion(band, table, near, cut=fp.CUTS[band]))
    checks.verify_graph(assertions, four=True)
