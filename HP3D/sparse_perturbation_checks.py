"""Rebuild all mixed coefficients independently and test the physical graph."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as powers
from math import prod
from random import Random

from dense_quintic_checks import Poly, var
import joint_clearance_checks as raw
import paired_cubic_checks as checks
from scan_ratio_checks import mul
import short_shift_checks as short
import sparse_perturbation as alg
from slot_cubic_checks import combine
import zero_match as zm

if not __debug__:
    raise RuntimeError('Enable assertions')


def rebuild(band, table):
    lo, b = band
    p = list(map(var, range(10)))
    v = var(10)
    h = sum(p, Poly())
    g, r = b*(h-p[0]), b*p[1]+Q(1, 2)*(var(11)+var(12))
    runs = [p[i+1]*(b/i) for i in range(2, 8)]
    x = b*p[9]+sum((i*a for i, a in enumerate(runs, 1)), Poly())
    N = [[sum(runs[k:], Poly())+sign*Q(1, 2)*var(19+k) for k in range(6)] for sign in (1, -1)]
    q = [h-g-r, r-Q(1, 2)*v, g-x-v, v]
    for i in (0, 1):
        n, j, d = N[i][:3]
        I = j+var(15+i)
        q.extend([n-I, I-j, var(13+i)-I+j, j-d, d, x-n-j-d, var(11+i)])
    q.extend(r-var(11+i)-var(17+i) for i in (0, 1))
    def add(band, off, z, fs, a, other, c, C):
        previous = short.added(band, off, z, fs, a, other, c, C)
        def o(k):
            return z(286-off+k)
        k = int(off != 0)
        n, j, d, n4, n5, n6 = N[k]
        L = h-g-v-r+var(11+k)
        three, four = d-n4, n4-n5
        # Move 36 into the pure price and replace the earlier 44 payment.
        bonus = (three-z(off+36))*L*other[2]+h*(four*o(69)-z(off+44)*other[6])
        for source, idx in ((three, 194), (n4, 195), (n5-n6, 210), (n6, 211)):
            bonus += source*(h*o(idx)+L*o(idx+2))
        bonus += h*((x-n-j-d-n4-n5)*o(209)+n5*(o(205)+o(208)))
        bonus += (g+v)*(four*o(206)+n5*o(207))
        guard = Q(7, 50) if lo < Q(41, 200) else Q(1, 4)
        w = (3-guard**2)*h+(2*guard-Q(9, 2))*x-Q(1, 2)*(n+other[0])
        col = 606 if off else 698
        return previous+Q(5, 4)*bonus+w*(three*z(col)+n4*z(col+1)+four*z(col+6)+n5*z(col+7))
    D, forms, fs, bounds = checks.expansion(band, None, raw.RAW, cut=Q(0), starts=True, clearance=True,
                                            parent=band, replacement=add, variables=(q, 25))
    rows, sub = table
    L = [forms[i] for i in (0, 12, 13, 8, 9, 10, 11, 33, 34, 35, 36, 37)]+p
    fs = [h, x, g, r, *N[0]]
    for (i, j), (w, _) in zip(powers(range(10), 2), rows, strict=True):
        D += p[i]*p[j]*combine(w, fs)
    for i, val, term in sub:
        D -= val*L[i]*(prod(L[k] for k in term) if len(term) == 2 else combine(term, p)**2)
    total = {k: a for k, a in D.items() if a}
    pure, aux = alg.expansion(band, table)
    assert total == pure | aux
    return total, bounds


def check_band(index, band, table):
    total, bounds = rebuild(band, table)
    rates = {}
    costs = []
    flow = [dict() for _ in range(10)]
    linear = dict.fromkeys(powers(range(10), 2), Q(0))
    higher = Q(0)
    for (i, j, k), c in total.items():
        assert 0 <= i <= j <= k and j < 25 and k < 805
        if k >= 25 and j < 10:
            rates.setdefault((i, j), {})[k-25] = c
            continue
        if k < 10:
            continue
        a = min(0, c) if (k if k < 25 else j) < 19 else -abs(c)
        if (j if k < 25 else i) >= 10:
            higher += abs(c)
        elif k < 25:
            linear[i, j] -= a
        elif a:
            flow[i][k-25] = flow[i].get(k-25, 0)+a
    A = min(total.get(key, 0)*Q(1, mul(key)) for key in powers(range(10), 3))
    B = max(c if i == j else c/2 for (i, j), c in linear.items())
    assert A >= alg.MARGINS[index] and B <= alg.FIRST[index] and higher < 1100
    assert A*200000**2 > (B+23)*200000+higher
    for f in flow:
        f[0] = f.get(0, 0)+13
        costs.append(f)
    obs = [var(i) for i in (0, 1, 2, 3, 29, 52, 71, 187, 199, 203)]
    for key, (price, terms) in zip(powers(range(10), 2), table[0], strict=True):
        raw_cost = sum((v*var(j) for j, v in rates.get(key, {}).items()), Poly())
        signed = raw_cost-combine(price, obs)+10*var(4)
        for j, w in terms:
            signed += w*sum((v*var(i-25) for (i,), v in bounds[j].items()), Poly())
        costs.append({j: v for (j,), v in signed.items() if v})
    print(band, len(total), 'nonzero coefficients, minimum', float(A), flush=True)
    return costs


def local():
    v = var(4)
    for i in (0, 286):
        for w in (var(3)+var(27+i)-var(2)-v, var(61+i), var(42+i)-var(52+i),
                  var(2)+v-var(27+i)-var(31+i)):
            yield w
            yield v-w
        for col in (29, 52, 71, 187, 199, 203):
            yield v-var(i+col)+var(286-i+col)


def trials():
    rng = Random(315)
    lines = zm.six.joint.FILE.with_name('joint_clearance_cases.txt').read_text().splitlines()
    def start(i):
        w = lines[i].split()
        return raw.counts({k: int(v) for k, v in zip(w[::2], w[1::2], strict=True)})
    for i, band in enumerate(zm.six.joint.BANDS):
        if i == 1:
            continue
        initial = start(i) if i != 2 else [2*a+5*b for a, b in zip(start(0), start(3), strict=True)]
        for j in range(22):
            word = '12'+'02'*(2+j)+'2'*(1+j%8)+'1'+''.join(rng.choices('012', k=16))+'1'
            z = [100*a+b for a, b in zip(initial, raw.counts({word: 1200, '1021': 13}), strict=True)]
            h = z[0]
            assert 0 < 200000*z[4] <= h and max(zm.base.conditions(z, band, Q(0), Q(1, 20))) <= 0
            p = alg.decompose(z, band)
            assert min(p[:19]) >= 0 and sum(p[:10]) == h and max(map(abs, p[11:])) <= z[4]
            q, y = alg.construct(p, band)
            assert tuple(q) == zm.six.point(z, band) and y == zm.direct(z)
            assert zm.six.pure(q, band)+zm.six.auxiliary(q, z, band) > 0
    print('132 positive-match mixtures', flush=True)


if __name__ == '__main__':
    tests = [{k: v for (k,), v in form.items() if v} for form in local()]
    for index, (band, table) in enumerate(zm.read().items()):
        tests.extend(check_band(index, band, table))
    assert len(tests) == 418
    trials()
    checks.verify_graph(tests, four=True, starts=True, clearance=True,
                        extra=(88, 122, 123, *range(186, 214), 600, 601, 606, 607, 612, 613))
