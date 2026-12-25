"""Expand the original slot factors and replay all supports on physical arcs."""
from fractions import Fraction as Q
from functools import cache
from math import prod
from random import Random

from clearance_overlap_checks import RAW, separate, counts
import core_band
from dense_quintic_checks import Poly, var
import joint_clearance as jc
import middle_gap
import paired_cubic_checks as check
from slot_cubic_checks import price, combine, COMMON
import window_sheet

if not __debug__:
    raise RuntimeError('Enable assertions')


@cache
def offers():
    bits = []
    for i in range(780):
        a = [0]*780
        a[i] = 1
        row = core_band.affine(a)
        if i in COMMON:
            bits.append([v*var(i) for v in row])
        else:
            assert not any(row)
    return [sum(x, Poly()) for x in zip(*bits, strict=True)]


def sources(i, band):
    j = 286-i
    ids = ((0, 124), (0, 126), (0, 128), (1, 124), (1, 125),
           (1, 126), (1, 127), (1, 128), (1, 129))
    sums = [Poly() for _ in ids]
    seen = 0
    for keys, coeff in RAW.items():
        if not {120+i, 121+i}.intersection(keys) or {i+29, i+31, i+170, i+171}.intersection(keys):
            continue
        k = int(121+i in keys)
        rest = list(keys)
        rest.remove(120+i+k)
        rest.remove(122+j+k)
        cls = next(a for a in rest if a-j in (51, 124, 125, 126, 127, 128, 129, 178, 179))
        rest.remove(cls)
        typ = {51: 124, 178: 127, 179: 126}.get(cls-j, cls-j)
        values = {j+25: band[0], j+41: Q(19, 20)-band[1], i+67: var(i+29)-var(i+61)}
        sums[ids.index((k, typ))] += Q(coeff, 8)*prod(values.get(a, var(a)) for a in rest)
        seen += 1
    assert seen == 58
    return sums


def rows(band, i):
    lo, hi = band
    H, X, G, R, V = map(var, range(5))
    A = price(H, X, G, R, V)
    conditions = [a-A for a in offers()]+[V-H*Q(1, 20), -V, lo*H-G, G-hi*H]
    psi, data = jc.tables()[band]
    group = G+V-var(i+27)
    feature = [H, X, G, R, V, *(var(i+k) for k in (29, 61, 52, 42, 71)), R-group, var(i+31)]
    def as_row(p):
        assert all(len(key) == 1 or not v for key, v in p.items())
        return {key[0]: v for key, v in p.items() if v}
    for q, terms in zip(psi, sources(i, band), strict=True):
        yield as_row(terms-combine(q, feature))
    for k, (center, coeff, rows) in enumerate(data):
        u = H-(G+V+group*(2-k)-var(i+31))
        v = var(408-i+k)
        wanted = combine(coeff, (H, u, R, X+V, v))
        assert coeff[-1] >= 0
        for j, row in enumerate(rows):
            assert all(s > 0 and 0 <= l < len(conditions) for l, s in row)
            left = Q(3*j, 20)-1
            right = left+Q(3, 20)
            lower = ((2*center)*(u+v)-center**2*H-(left+right)*(u-v)+left*right*H)*Q(1, 4)
            yield as_row(lower-wanted+sum(s*conditions[l] for l, s in row))


def audit():
    tests = []
    for band in jc.BANDS:
        for i in (0, 286):
            for x, y in zip(rows(band, i), jc.rows(band, i), strict=True):
                assert x == {k: v for k, v in y.items() if v}
                tests.append(x)
    print(len(tests), 'identical linear tests', flush=True)
    assert len(tests) == 406
    check.verify_graph(tests, four=True, starts=True, clearance=True, extra=(122, 123))


def direct(z, band):
    # Obtain the last sixteen terms by removing the old 116 in the raw expansion.
    value = separate(z, band, 0, jc.CAP, 1)-separate(z, band, 0, jc.CAP, 0)
    unit = [Q(k, z[0]) for k in z]
    h, x, g, r, v = unit[:5]
    for i in (0, 286):
        j = 286-i
        f = lambda k: unit[k+i]
        o = lambda k: unit[k+j]
        features = [h, x, g, r, v, f(29), f(61), f(52), f(42), f(71), r-g-v+f(27), f(31)]
        psi, prices = jc.tables()[band]
        for idx, (t, l, source) in enumerate(zip(
                (0, 0, 0, 1, 1, 1, 1, 1, 1), (124, 126, 128, 124, 125, 126, 127, 128, 129),
                sources(i, band), strict=True)):
            weight = o(l)
            actual = sum(vv*unit[k] for (k,), vv in source.items())
            bound = sum(a*b for a, b in zip(psi[idx], features, strict=True))
            assert bound <= actual
            a = h-g-v-(2-t)*(g+v-f(27))+f(31)
            b = o(122+t)
            d = 1-x-(3-t)*(o(29)+v-o(61))-o(42)
            u, w, y, k, slope = prices[t][1]
            line = u+w*a+y*r+k*(x+v)+slope*b
            assert line <= a*b <= f(120+t)*b and d <= b
            value += weight*(actual*line-(actual-bound)*slope*(b-d))
    return value


def trials():
    rng = Random(309)
    cases = jc.FILE.with_name('joint_clearance_cases.txt').read_text().splitlines()
    for band, text in zip(jc.BANDS, cases, strict=True):
        words = text.split()
        initial = counts({k: int(v) for k, v in zip(words[::2], words[1::2], strict=True)})
        tested = 0
        for j in range(21):
            z = initial
            if j:
                w = ''.join(rng.choices('012', k=23))+'1'
                z = [a+b for a, b in zip(initial, counts({w: 1}), strict=True)]
            h, x, g, r, v = z[:5]
            costs = jc.base.conditions(z, band, 0, jc.CAP)
            assert max(costs) <= 0
            exact = sum(Q(c, 8)*prod(Q(z[i], h) for i in ids) for ids, c in RAW.items())
            joint = jc.total(z, band)/h**3
            assert joint == direct(z, band) <= exact
            old = jc.co.total(z, band, 0, jc.CAP)/h**3
            q = middle_gap.point(z, band)
            base = (middle_gap.pure(q, band)+middle_gap.auxiliary(q, z, band))/h**3
            full = window_sheet.score(z)-price(h, x, g, r, v)/h
            assert old < joint and base-old+exact <= full
            if band == jc.BANDS[2]:
                assert max(costs[:37]) < 0 and base < 0 < base-old+joint
            if not j:
                values = (Q(g, h), Q(v, h), base, base-old+joint, base-old+exact, full)
                print(band, [round(float(a), 9) for a in values], flush=True)
            tested += 1
        assert tested == 21


if __name__ == '__main__':
    trials()
    audit()
