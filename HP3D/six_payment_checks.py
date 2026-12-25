"""Check length-six charges on physical words and price the original extra terms."""
from fractions import Fraction as Q
from math import prod
from random import Random

import joint_clearance_checks as joint
import middle_gap as mg
import six_payments as six
from slot_cubic_checks import physical, price
import window_sheet

if not __debug__:
    raise RuntimeError('Enable assertions')


def signed(z, i):
    h, x, g, _, v = z[:5]
    def f(j):
        return z[i+j]
    def path(j):
        return z[596+(92 if i else 0)+j]
    n, u, I = f(29), f(61), f(42)
    n2, n3, n4, n5, n6 = f(52), f(71), f(187), f(199), f(203)
    for w in (n3-n4-f(36), f(36)-f(186), n4-n5-f(44), f(44)-f(198),
              n5-f(200), n5-n6-f(202), f(73)-n4-n5-f(201), n-I-f(87),
              h-x-path(0), h-x-n-path(1)):
        yield -w
        yield w
    yield f(201)-n6
    yield f(43)-x
    yield f(57)-x
    yield f(57)+f(31)-f(27)
    yield f(89)+4*(g+v)-3*f(27)-h
    for a, lower, upper in ((2, n3, n2), (8, n4, n3), (14, n5, n4)):
        yield path(a+1)-lower
        yield lower-path(a+1)
        yield upper-lower-path(a)
        yield path(a+4)+x-h
        yield h-x-path(a+4)
        yield path(a+5)+2*x+n-h
        if a != 2:
            yield path(4)-path(a+2)
    yield path(2)+path(8)+path(14)+u+n5-I


def windows():
    cols = (27, 29, 31, 36, 42, 43, 44, 52, 57, 61, 71, 73, 87, 89, 186, 187,
            198, 199, 200, 201, 202, 203, *range(596, 616))
    words, arcs, size = physical(cols)
    for i in (0, 286):
        for index, values in enumerate(zip(*(signed(z, i) for z in words), strict=True)):
            pot = [0]*size
            for _ in range(size):
                old = pot.copy()
                for a, b, key in arcs:
                    pot[a] = min(pot[a], pot[b]+values[key])
                if old == pot:
                    break
            assert all(pot[a]-pot[b] <= values[key] for a, b, key in arcs), (i, index)
        assert index == 45
    print(len(arcs)*92, 'physical arc tests', flush=True)


def selection():
    old, _ = joint.check.retained()
    old.update(joint.RAW)
    tab = {tuple(sorted(keys)): c for c, keys in window_sheet.terms()}
    for i, j in ((0, 286), (286, 0)):
        k = tuple(sorted((44+i, 69+j)))
        old[k] = tab[k]
    assert len(old) == 262 and old.items() <= tab.items()
    skip = set()
    for i, j in ((0, 286), (286, 0)):
        for k in (90, 93):
            skip.add(tuple(sorted((i+k, i+k+2, j+k+1))))
    assert len(skip) == 4 and all(tab[k] == 10 and k not in old for k in skip)
    extra = {k: c for k, c in tab.items() if k not in old and k not in skip}
    assert len(extra) == 80 and min(extra.values()) > 0
    return old, extra


def direct(z, band, extra):
    h = z[0]
    q = mg.point(z, band)
    start = (mg.pure(q, band)+mg.auxiliary(q, z, band))/h**3
    start += joint.direct(z, band)-joint.separate(z, band, 0, Q(1, 20), 2)
    vals = [Q(k, h) for k in z]
    _, x, g, r, v = vals[:5]
    lo, hi = band
    t, a, guard = ((Q(1, 8), Q(1, 10), Q(7, 50)) if lo < Q(41, 200)
                   else (Q(1, 5), Q(3, 20), Q(1, 4)))
    def tangent(p, u):
        return u*(2*p-u)
    out, used = start, set()
    for i, j in ((0, 286), (286, 0)):
        def f(k):
            return vals[k+i]
        def o(k):
            return vals[k+j]
        def take(coeff, *key):
            ids = tuple(sorted(key))
            assert extra[ids] == coeff and ids not in used
            used.add(ids)
            return Q(coeff, 8)*prod(vals[k] for k in ids)
        ell = f(51)
        out += Q(1, 8)*ell**2*(tangent(o(57), max(Q(3, 25), lo-Q(9, 100)))
                                 -tangent(o(57), Q(3, 25)))
        out += Q(5, 4)*f(44)*(o(69)-o(73))
        for src, k in ((186, 194), (187, 195), (202, 210), (203, 211)):
            out += take(10, i+src, j+k)+take(10, i+src, j+k+2, i+33)
        out += take(10, i+198, j+206, i+25)+take(10, i+199, j+205)
        out += take(10, i+199, j+207, i+25)+take(10, i+200, j+208)
        out += take(10, i+201, j+209)
        actual = take(10, i+87, i+89, j+88)
        out += actual-Q(5, 4)*f(87)*o(88)*(f(89)-1+4*f(25)-3*f(27))
        first = take(3, i+29, i+51, j+43, j+57)
        second = take(3, i+51, i+53, j+31, j+57)
        mu = g+v
        m = o(29)
        b = max(Q(13, 100), lo-Q(7, 50))
        diff = m+v-mu+o(27)
        approx = tangent(o(43)+diff/2, b)-Q(271, 4000)*(m+v)-min(Q(1, 2), hi)*(mu-o(27))/4
        low = Q(3, 8)*ell*(f(29)*approx+o(31)*tangent(f(53), a))
        assert low <= first+second
        out += low
        def product(n):
            return tangent(x-n/2, t)-Q(271, 4000)*n
        out += m*(o(31)*product(f(29))+f(31)*product(m))/2
        left, right = ((598, 690) if i == 0 else (690, 598))
        shifted, reduced = 0, 0
        for offset in (0, 6, 12):
            for bit in (0, 1):
                a1, a2 = left+offset+bit, right+offset+2+bit
                tail = right+offset+4
                shifted += take(12, a1, a2, tail)+take(4, a1, a2, tail+1)
                shifted += take(4, a1, a2, tail, left-1)+take(4, a1, a2, tail, right-2)
        for k, src, nxt in ((0, f(42)-f(61)-f(71), f(71)),
                            (6, f(36), f(187)), (12, f(44), f(199))):
            reduced += src*vals[right+k+2]+nxt*vals[right+k+3]
        reduced *= 3-Q(9, 2)*x-(f(29)+m)/2+tangent(x, guard)
        assert reduced <= shifted
        out += reduced
    assert used == set(extra)
    return out


def trials():
    old, extra = selection()
    rng = Random(311)
    cases = six.joint.FILE.with_name('joint_clearance_cases.txt').read_text().splitlines()
    for band, text in zip(six.joint.BANDS, cases, strict=True):
        words = text.split()
        initial = joint.counts({k: int(v) for k, v in zip(words[::2], words[1::2], strict=True)})
        for j in range(31):
            z = initial
            if j:
                w = ''.join(rng.choices('012', k=23))+'1'
                z = [a+b for a, b in zip(initial, joint.counts({w: 1, '0122222221': 1}), strict=True)]
            h, x, g, r, v = z[:5]
            assert max(six.base.conditions(z, band, 0, six.joint.CAP)) <= 0
            q = six.point(z, band)
            assert len(q) == 26 and min(q) >= 0 and six.collapse(q) == mg.point(z, band)
            assert six.feature(q) == (*z[:5], *six.base.observed(z, 0), *six.base.observed(z, 286),
                                       *(z[k+i] for k in six.MORE for i in (0, 286)))
            forms = six.forms(q, band)
            assert len(forms) == 71 and min(forms) >= 0 and forms[-1] == 0
            lower = (six.pure(q, band)+six.auxiliary(q, z, band))/h**3
            assert lower == direct(z, band, extra)
            target = price(h, x, g, r, v)/h
            exact = Q(7, 2)+Q(g, h)-target
            exact += sum(Q(c, 8)*prod(Q(z[k], h) for k in ids) for ids, c in (old | extra).items())
            assert 0 < lower <= exact <= window_sheet.score(z)-target
            if not j:
                print(band, round(float(lower), 9), round(float(exact), 9), flush=True)


if __name__ == '__main__':
    trials()
    windows()
