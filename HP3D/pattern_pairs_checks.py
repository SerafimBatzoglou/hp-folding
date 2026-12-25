"""Independent raw-slot reconstruction and replay on physical windows."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as powers, product
from math import prod

from dense_quintic_checks import Poly, var
import paired_cubic_checks as phys
from reservation_bound_checks import physical as cycle
from scan_budget_checks import deviations
from scan_cone_checks import observe
from scan_ratio_checks import mul
from slot_cubic_checks import combine, price
from sparse_perturbation_checks import rebuild
import pattern_pairs as alg

if not __debug__:
    raise RuntimeError('Enable assertions')


def components(band, isolated=False):
    total, conditions = rebuild(band, ([([0]*10, []) for j in range(55)], []))
    E = [sum((a*var(i-25) for (i,), a in row.items()), Poly()) for row in conditions]
    h, x, g, r, v = map(var, range(5))
    E[37] = v-Q(1, 20)*h
    E[38] = Q(1, 200)*h-v
    b = band[1]
    d = deviations()
    m = [(var(i)+var(i+286))*Q(1, 2) for i in (29, 52, 71, 187, 199, 203)]
    M = g+v-Q(1, 2)*(var(27)+var(313))
    Y = [h, x, g, M, *m, 10*(var(61)+var(347)),
         20*v-10*(var(61)+var(347)), 20*(r-M)]
    if isolated:
        Y.append(10*(d[5]+d[6]))
        Y[10] -= Y[13]
    mass = [h-(1/b)*g, (1/b)*M, (1/b)*(g-x-M-m[0])]
    mass.extend(((k+2)/b)*(m[k]-m[k+1]) for k in range(5))
    mass.extend([(7/b)*m[5], (1/b)*(x-sum(m, Poly()))])
    assert not any((sum(mass, Poly())-h).values())
    K = [[Poly() for _ in range(15)] for _ in range(15)]
    linear = [[Poly() for _ in range(15)] for _ in range(10)]
    rates = {ij: Poly() for ij in powers(range(len(Y)), 2)}
    base = Poly()
    for (i, j, k), w in total.items():
        if k < 10:
            base += w*var(i)*var(j)*var(k)
        elif j < 10:
            rates[i, j] += w*(d[k-10] if k < 25 else var(k-25))
        elif k < 25:
            K[j-10][k-10] += w*(mass+d)[i]
        elif i >= 10:
            K[i-10][j-10] += w*var(k-25)
        else:
            linear[i][j-10] += w*var(k-25)
    for i, row in enumerate(linear):
        rates[i, 10] = Q(1, 20)*sum(row[:5], Poly())
        rates[i, 11] = Q(1, 20)*(row[0]+row[7]+row[8])
        if isolated:
            rates[i, 12] = Q(1, 20)*(row[1]+row[2])
            rates[i, 10] -= rates[i, 12]
            rates[i, 13] = rates[i, 10]+Q(1, 20)*(row[5]+row[6])
    rays = []
    for _, word in alg.scan_cone.examples():
        raw = observe(cycle(word))
        rays.append([Q(x, raw[0]) for x in raw])
    assert len(rays) == 67
    return E, rays, d, Y, K, linear, rates, base


def payments(band, data):
    isolated = len(data['H'][0]) == 4
    E, rays, _, Y, K, linear, rates, _ = components(band, isolated)
    def correction(terms):
        return sum((w*E[i] for i, w in terms), Poly())
    def quad(r):
        return combine(r, [combine(r, row) for row in K])
    diag = list(map(quad, rays))
    def weights(j, costs):
        r = rays[j]
        u = (r[3]+r[4])/2
        total = u*costs[0]+(1-u)*costs[1]
        if isolated:
            total += (r[1]+r[2])*Q(1, 2)*costs[2]
            total += (r[5]+r[6])*Q(1, 2)*(costs[3]-costs[0])
        return total
    def pay(i, j):
        return weights(j, data['H'][i])
    for (i, j), terms in zip(powers(range(67), 2), data['G'], strict=True):
        joint = quad([x+y for x, y in zip(rays[i], rays[j], strict=True)])
        cross = joint-diag[i]-diag[j]-(pay(i, j)+pay(j, i))*Y[0]
        yield Q(1, 2)*cross+correction(terms)
    for (i, j), (value, terms) in zip(product(range(10), range(67)), data['B'], strict=True):
        full = combine(rays[j], linear[i])
        anchor = 20*weights(j, [rates[i, k] for k in range(10, len(Y))])
        if isinstance(value, tuple):
            h, x, g, M, *m = Y[:10]
            b = band[1]
            q = [h-(1/b)*g, (1/b)*M, (1/b)*(g-x-M-m[0])]
            q.extend(((s+2)/b)*(m[s]-m[s+1]) for s in range(5))
            q.extend([(7/b)*m[5], (1/b)*(x-sum(m, Poly()))])
            bound = combine(value, q+Y[10:])
        else:
            bound = value*Y[0]
        yield full-anchor-bound+correction(terms)


def verify(tests, primary):
    checks = []
    for expr, row in zip(tests, primary, strict=True):
        f = {i: a for (i,), a in expr.items() if a}
        assert f == {i: a for i, a in row.items() if a}
        checks.append(f)
    phys.verify_graph(checks, four=True, starts=True, clearance=True,
                      extra=(88, 122, 123, *range(186, 214), 600, 601, 606, 607, 612, 613))


if __name__ == '__main__':
    for band, table in alg.prices().items():
        print(band, flush=True)
        verify(payments(band, table), alg.payments(band, table))
