"""Independent substitution in the original products and backward physical potentials."""
from fractions import Fraction as Q
from math import prod
from random import Random

import clearance_overlap as co
import four_prices as fp
from long_cubic_checks import counts
from slot_cubic_checks import physical, price
from window_sheet import score, terms

if not __debug__:
    raise RuntimeError('Enable assertions')

BAND = Q(164, 1000), Q(187, 1000)
CAP = Q(1, 40)
EXAMPLES = (
    {'0': 728933, '2': 24000, '01': 35674, '001': 843, '0000101': 741,
     '00001222222221': 12000},
    {'0': 725908, '2': 43181, '01': 27069, '00101': 5195, '0001': 941,
     '0012221': 5395, '00000122222221': 7805},
)
RAW = {tuple(sorted(ids)): c for c, ids in terms() if {120, 121, 406, 407}.intersection(ids)}
assert len(RAW) == 132


def checks(z, i):
    h, x, g, r, v = z[:5]
    def b(k):
        return z[k+i]
    G = g+v
    n, marker, u, start = b(29), b(42), b(61), b(31)
    a = G-b(27)
    for k, val in ((170, marker), (171, n-marker), (174, a), (175, a+G),
                   (176, a+n+v+start), (177, start+a), (179, u+b(52)-marker),
                   (121, h-G+start-a)):
        yield val-b(k)
        yield b(k)-val
    yield b(120)+2*a-start+G-h
    yield b(27)-v-x-n
    spare = v-b(39)-b(40)
    yield spare
    yield b(134)-x-v
    yield b(137)+2*b(136)+2*b(173)+n-x-v
    for k in (2, 3):
        yield h-G-b(123-k)
        yield h-x-v-b(125-k)
        yield b(125-k)-h+g+(k-1)*r
        slack = b(125-k)-h+x+marker+k*(n+v-u-spare)
        yield slack
        yield slack-(k-1)*(2*n-u-b(63)+x+v-b(27))


def windows():
    labels, edges, size = physical((27, 29, 31, 39, 40, 42, 52, 61, 63,
                                    120, 121, 122, 123, 134, 136, 137, 170, 171, 173,
                                    174, 175, 176, 177, 179))
    done = 0
    for i in (0, 286):
        for values in zip(*(checks(z, i) for z in labels), strict=True):
            pot = [0]*size
            for _ in range(size):
                before = pot.copy()
                for a, b, k in edges:
                    pot[a] = min(pot[a], pot[b]+values[k])
                if before == pot:
                    break
            assert all(pot[a] <= pot[b]+values[k] for a, b, k in edges)
            done += 1
    assert done == 62
    print(done*len(edges), 'physical arc inequalities', flush=True)


def separate(z, band, cut, cap, mode):
    """Mode 0 uses the earlier 116. Modes 1 and 2 include all 132."""
    lo, hi = band
    h, x, g, r, v = z[:5]
    theta = Q(725 if lo < Q(27, 100) else 540 if lo < Q(2, 5) else 380, 1000)
    def f(k):
        return Q(z[k], h)
    out = 0
    seen = set()
    for i, j in ((0, 286), (286, 0)):
        for t in (0, 1):
            first, second = i+120+t, j+122+t
            af = f(0)-f(2)-f(4)-(2-t)*(f(2)+f(4)-f(i+27))+f(i+31)
            bf = f(0)-f(1)-(3-t)*(f(j+29)+f(4)-f(j+61))-f(j+42)
            U = 1-lo-cut
            L = U*bf+(1-Q(49, 1000)-cut)*(af-U)
            theta1 = theta+t*Q(3, 50)
            S = f(3)-f(2)-f(4)+f(i+27)
            old = theta1*(2*(1-f(2))-(3-2*t)*f(3)+f(i+61)-2*f(4)+(1-t)*S-theta1)
            old -= f(3)/8+Q(17, 400)*f(4)
            constant = max(0, 1-(2-t)*hi-2*cap)*max(0, 1-(3-t)*hi)
            if mode == 2:
                surplus = ((3-t)*(f(4)-f(j+39)-f(j+40))
                           +(2-t)*(2*f(j+29)-f(j+61)-f(j+63)+f(1)+f(4)-f(j+27)))
                out += Q(3, 4)*U*surplus*f(j+124+t)*(f(1)+f(4)-t*f(i+29))
            for ids, w in RAW.items():
                if first not in ids:
                    continue
                assert second in ids and ids not in seen
                seen.add(ids)
                extra = any(i+k in ids for k in (29, 31, 170, 171))
                if extra and mode == 0:
                    continue
                pair = (old if i+31 in ids else constant) if extra else (L if mode == 2 else old)
                values = {first: pair, second: 1, j+25: lo+cut, j+41: 1-hi-cap}
                out += Q(w, 8)*prod(values.get(k, f(k)) for k in ids)
    assert len(seen) == 132
    return out


def trial(z, band, cut, cap):
    h = z[0]
    a = co.total(z, band, cut, cap, overlap=False)/h**3
    b = co.total(z, band, cut, cap)/h**3
    exact = sum(Q(w, 8)*prod(Q(z[k], h) for k in ids) for ids, w in RAW.items())
    assert a == separate(z, band, cut, cap, 1)
    assert b == separate(z, band, cut, cap, 2)
    assert max(a, b) <= exact
    return a, b, exact


def examples():
    for i, mix in enumerate(EXAMPLES):
        z = counts(mix)
        h, x, g, r, v = z[:5]
        affine = max(fp.base.conditions(z, BAND, Q(0), CAP)[:37])/h
        a, b, exact = trial(z, BAND, Q(0), CAP)
        q = fp.point(z, BAND, Q(0))
        old = (fp.pure(q, BAND, Q(0))+fp.auxiliary(q, z, BAND, Q(0)))/h**3
        rem = old-separate(z, BAND, Q(0), fp.CAP, 0)
        full = score(z)-price(h, x, g, r, v)/h
        values = affine, old, rem+a, rem+b, rem+exact, full
        print('Excesses', [round(float(v), 9) for v in values], flush=True)
        assert affine < 0 and old < 0 and rem+a < 0 and rem+b <= rem+exact <= full
        assert (rem+b > 0) == (i == 0) and full > 0


def trials():
    rng = Random(306)
    for k in range(120):
        word = ''.join(rng.choices('012', k=16))+'1'
        mix = {'0': 200, '2': 80, '120221': 6, '122121': 2, '122212': 3,
               '0002': 8, word: 3}
        mix['0'] += 3*k
        z = counts(mix)
        h, _, g, _, v = z[:5]
        band = next(b for b in fp.BANDS if b[0]*h <= g <= b[1]*h)
        trial(z, band, Q(v, 2*h), fp.CAP)
    print('120 perturbed physical mixtures')


if __name__ == '__main__':
    examples()
    trials()
    windows()
