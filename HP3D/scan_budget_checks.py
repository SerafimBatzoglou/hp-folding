"""Direct slot substitution and reversed potentials on the physical graph."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as powers, product

from dense_quintic_checks import Poly, var
import paired_cubic_checks as physical
from scan_ratio_checks import mul
import scan_budget as alg
from slot_cubic_checks import combine
import sparse_perturbation_checks as raw
import zero_match as zm

if not __debug__:
    raise RuntimeError('Enable assertions')


def deviations():
    v = var(4)
    cols = [v]
    for pair in ((var(3)-var(2)-v+var(27+i) for i in (0, 286)),
                 (var(i+61) for i in (0, 286)),
                 (var(i+42)-var(i+52) for i in (0, 286)),
                 (var(2)+v-var(i+31)-var(i+27) for i in (0, 286))):
        cols.extend(pair)
    cols.extend(var(k)-var(k+286) for k in (29, 52, 71, 187, 199, 203))
    return cols


def tests(d):
    v = d[0]
    for i in (0, 1):
        yield d[1+i]
        yield v-d[1+i]
        yield d[7+i]
        yield v-d[7+i]-d[3+i]
        yield d[5+i]
        yield d[3+i]-d[5+i]
    for coeff in product((0, 1), repeat=6):
        if any(coeff):
            a = combine(coeff, d[9:])
            yield v+a
            yield v-a


def vertex_minimum(costs):
    # The normalized domain is enlarged to a product of two segments,
    # two tetrahedra and two six-dimensional simplices.
    left = [(0, 0, 0), (0, 0, 1), (1, 0, 0), (1, 1, 0)]
    return min(costs[0]+a*costs[1]+b*costs[2]+c*costs[3]+f*costs[4]
               +d*costs[5]+g*costs[6]+e*costs[7]+j*costs[8]
               for a, b, (c, d, e), (f, g, j) in product(range(2), range(2), left, left))+min(
                   r+s for r, s in product([0]+costs[9:15], [0]+costs[15:]))


def band_tests(idx, band, table, rows, d):
    total, bounds = raw.rebuild(band, table)
    base = min(total.get(k, 0)*Q(1, mul(k)) for k in powers(range(10), 3))
    assert base >= alg.A[idx]
    pairs = {key: Poly() for key in powers(range(10), 2)}
    flow = [[Poly() for _ in range(15)] for i in range(10)]
    high = Poly()
    pure = [0]*10
    for (i, j, k), c in total.items():
        assert 0 <= i <= j <= k and j < 25 and k < 805
        if k < 10:
            continue
        if j < 10:
            pairs[i, j] += c*(d[k-10] if k < 25 else var(k-25))
        elif k >= 25 and i < 10:
            flow[i][j-10] += c*var(k-25)
        else:
            cost = abs(c) if (k if k < 25 else j) >= 19 else max(0, -c)
            if k >= 25:
                high += cost*var(k-25)
            elif i < 10:
                pure[i] += cost
            else:
                pure = [a+cost*Q(1, 20) for a in pure]
    yield (140-max(pure))*var(0)-high
    E = [sum((w*var(k-25) for (k,), w in b.items()), Poly()) for b in bounds]
    def price(extra):
        assert all(0 <= j < 41 and w >= 0 for j, w in extra)
        return sum((w*E[j] for j, w in extra), Poly())
    observed = list(map(var, (0, 1, 2, 3, 29, 52, 71, 187, 199, 203)))
    for key, (p, extra) in zip(pairs, table[0], strict=True):
        factor = alg.K[idx]*(1 if key[0] == key[1] else 2)
        if not idx and key == (0, 0):
            factor += 1
        yield pairs[key]-combine(p, observed)+price(extra)+factor*var(4)
    stream = iter(rows)
    for y in flow:
        costs = []
        for item in y+[-a for a in y[9:]]:
            c, terms = next(stream)
            costs.append(c)
            yield item+price(terms)-c*var(0)
        assert vertex_minimum(costs) >= -alg.W[idx]
    assert not list(stream)
    k = alg.K[idx]+(Q(23, 187)**2 if idx == 0 else 0)
    assert base*7500 > k+alg.W[idx]+Q(140, 7500)
    assert k+alg.W[idx]+7+Q(140, 7500) < 14
    print(band, len(total), 'verified coefficients', flush=True)


def main():
    assert alg.SLOPE == 14 and alg.ETA == Q(1, 7500)
    d = deviations()
    checks = list(tests(d))
    prices = alg.read()
    for idx, (band, table) in enumerate(zm.read(alg.FILE).items()):
        checks.extend(band_tests(idx, band, table, prices[band], d))
    assert len(checks) == 1734
    physical.verify_graph([{k: w for (k,), w in f.items() if w} for f in checks],
                          four=True, starts=True, clearance=True,
                          extra=(88, 122, 123, *range(186, 214), 600, 601, 606, 607, 612, 613))


if __name__ == '__main__':
    main()
