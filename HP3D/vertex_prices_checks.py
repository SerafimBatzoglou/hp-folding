"""Reconstruct all price comparisons from the contact products on physical windows."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as powers, product
from math import prod

from dense_quintic_checks import Poly, var
import paired_cubic_checks as physical
from reservation_bound_checks import physical as cycle
from scan_budget_checks import deviations
from scan_cone_checks import observe
from scan_ratio_checks import mul
from slot_cubic_checks import combine, price
from sparse_perturbation_checks import rebuild
import vertex_prices as alg

if not __debug__:
    raise RuntimeError('Enable assertions')


def main_forms(q, band, cap):
    l, b = band
    h = sum(q[:10], Poly())
    g, r = b*(h-q[0]), b*q[1]
    exact = [q[i+2]*(b/(i+1)) for i in range(1, 7)]
    x = sum((i*a for i, a in enumerate(exact, 1)), Poly())+b*q[9]
    counts = [sum(exact[i:], Poly()) for i in range(6)]
    assert not any((g-r-x-counts[0]-b*q[2]).values())
    Y = [h, x, g, r, *counts]
    A = price(h, x, g, r, 0)
    B = A+2*cap*h
    forms = [h-g, g-l*h, b*h-g, A-Q(1, 200)*(744*h-138*g-145*r),
             A-Q(1, 200)*(720*h-75*g-112*r), A-Q(1, 50)*(149*h+50*g-60*x),
             A-Q(1, 12)*(35*h+12*g-9*x), B-Q(543, 128)*(h-g)-Q(347, 256)*r,
             B-Q(8877, 2000)*h+Q(827, 200)*g+Q(427, 200)*r,
             B-Q(1, 60)*(205*h+9*g-157*r), B-Q(1, 15)*(49*h+6*g-37*r),
             B-Q(1, 96)*(311*h+41*g-216*r)]
    if len(q) == 11:
        forms.append(20*cap*h-q[10])
        Y.append(q[10])
    return forms+q, Y


def reprice(band, table):
    lo, b = band
    cap, n, prices, deductions = table
    tx = [var(i) for i in range(n)]
    forms, counts = main_forms(tx, band, cap)
    total, conditions = rebuild(band, ([([0]*10, []) for j in range(55)], []))
    E = [sum((a*var(i-25) for (i,), a in row.items()), Poly()) for row in conditions]
    E[37] = var(4)-cap*var(0)
    def correction(entries):
        return sum((w*E[j] for j, w in entries), Poly())
    h, x, g, r = map(var, range(4))
    d = deviations()
    m = [(var(i)+var(i+286))*Q(1, 2) for i in (29, 52, 71, 187, 199, 203)]
    M = g+d[0]-Q(1, 2)*(var(27)+var(313))
    Y = [h, x, g, M, *m]
    if n == 11:
        Y.append(10*(var(61)+var(347)))
    mass = [h-(1/b)*g, (1/b)*M, (1/b)*(g-x-M-m[0])]
    mass.extend(((k+2)/b)*(m[k]-m[k+1]) for k in range(5))
    mass.extend([(7/b)*m[5], (1/b)*(x-sum(m, Poly()))])
    assert not any((sum(mass, Poly())-h).values())
    K = [[Poly() for _ in range(15)] for _ in range(15)]
    linear = [[Poly() for _ in range(15)] for _ in range(10)]
    rates = {ij: Poly() for ij in powers(range(n), 2)}
    base = Poly()
    for (i, j, k), w in total.items():
        if k < 10:
            base += w*tx[i]*tx[j]*tx[k]
        elif j < 10:
            rates[i, j] += w*(d[k-10] if k < 25 else var(k-25))
        elif k < 25:
            K[j-10][k-10] += w*(mass+d)[i]
        elif i >= 10:
            K[i-10][j-10] += w*var(k-25)
        else:
            linear[i][j-10] += w*var(k-25)
    if n == 11:
        for i in range(10):
            rates[i, 10] = Q(1, 20)*(linear[i][3]+linear[i][4])

    rays = []
    for _, word in alg.scan_cone.examples():
        if word != '0222':
            raw = observe(cycle(word))
            rays.append([Q(x, raw[0]) for x in raw])
    assert len(rays) == 66
    costs = {}
    for (i, j), ((value,), terms) in zip(powers(range(21), 2), prices['G'], strict=True):
        k, l = i if i < 15 else i-6, j if j < 15 else j-6
        sign = -1 if i < 15 <= j else 1
        yield Q(sign, 2)*(K[k][l]+K[l][k])-value*h+correction(terms)
        costs[i, j] = costs[j, i] = value
    def positive(w):
        return [(i+6 if a < 0 else i, abs(a)) for i, a in enumerate(w) if a]
    pos = list(map(positive, rays))
    losses = [cap*min([0]+[sum(a*c*costs[i, j] for (i, a), (j, c) in product(u, v))
                           for v in pos]) for u in pos]
    L = {}
    for (i, a), (coef, terms) in zip(product(range(10), range(66)), prices['B'], strict=True):
        charge = combine(rays[a], linear[i])
        if n == 11:
            charge -= (rays[a][3]+rays[a][4])*10*rates[i, 10]
        yield charge-combine(coef, mass)+correction(terms)
        L[i, a] = combine(coef, tx[:10])+losses[a]*counts[0]

    differences = [sum((tx[i]*L[i, j] for i in range(10)), Poly()) for j in range(66)]
    for pair, (w, terms) in zip(rates, prices['F'], strict=True):
        i, j = pair
        terms1, terms2 = w[:n], w[n:]
        yield rates[pair]-combine(terms1, Y)+combine(terms2, d)+correction(terms)
        base += tx[i]*tx[j]*combine(terms1, counts)
        for a in range(66):
            differences[a][pair] = differences[a].get(pair, 0)-sum(
                u*v for u, v in zip(rays[a], terms2, strict=True))
    assert all(min(row.values()) >= 0 for row in differences)
    for j, c, ids in deductions:
        assert c >= 0
        factor = prod(forms[k] for k in ids) if len(ids) == 2 else combine(ids, tx)**2
        base -= c*forms[j]*factor
    minimum = min(base.get(ids, 0)*Q(1, mul(ids)) for ids in powers(range(n), 3))
    assert minimum > 0
    print(band, cap, len(total), 'coefficients, cubic minimum', minimum, flush=True)


def verify(data):
    checks = []
    for band, table in data.items():
        for test, row in zip(reprice(band, table), alg.program(band, table), strict=True):
            linear = {i: a for (i,), a in test.items() if a}
            assert linear == {i: a for i, a in row.items() if a}
            checks.append(linear)
    physical.verify_graph(checks, four=True, starts=True, clearance=True,
                          extra=(88, 122, 123, *range(186, 214), 600, 601, 606, 607, 612, 613))


if __name__ == '__main__':
    verify(alg.read())
