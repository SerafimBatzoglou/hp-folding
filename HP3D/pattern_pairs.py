"""A common group-loss statistic and two prices per scan pattern."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as powers
from math import lcm, prod
from pathlib import Path

from dense_quintic_checks import Poly, var
from paired_cubic import COMMON, conditions, Form, potentials
from run_capacity import demand
import scan_cone
from scan_ratio_checks import mul
import vertex_prices as vp
import zero_match as zm

if not __debug__:
    raise RuntimeError('Enable assertions')

PRICES = Path(__file__).with_name('pattern_pairs_prices.txt')
SCALE = 10**12
LOW = Q(1, 200)
HIGH = Q(1, 20)


def rays():
    return [tuple(Q(x, r[0]) for x in r) for r, w in scan_cone.examples()]


def parse(a, start, limit):
    assert len(a) >= start
    head = tuple(Q(x, SCALE) for x in a[:start])
    terms = tuple((i, Q(w, SCALE)) for i, w in zip(a[start::2], a[start+1::2], strict=True))
    assert all(0 <= i < limit and w > 0 for i, w in terms)
    return head, terms


def prices(path=PRICES, *, isolated=False, affine=False):
    assert isolated or not affine
    data = {}
    for line in path.read_text().splitlines():
        tag, *args = line.split()
        if tag == '@':
            band = tuple(map(Q, args))
            assert band in zm.BANDS and band not in data
            data[band] = rows = {'H': [], 'G': [], 'B': []}
            continue
        a = list(map(int, args))
        if tag == 'H':
            assert len(a) == (4 if isolated else 2)
            rows[tag].append(tuple(Q(x, SCALE) for x in a))
        elif tag == 'G':
            rows[tag].append(parse(a, 0, 41)[1])
        else:
            assert tag == 'B'
            w, terms = parse(a, 14 if affine else 1, 41)
            rows[tag].append((w if affine else w[0], terms))
    assert data
    for table in data.values():
        assert tuple(map(len, table.values())) == (67, 2278, 670)
    return data


def domain(band, low=LOW, high=HIGH):
    hs = [conditions([int(i == j) for j in range(780)], band, low, high) for i in COMMON]
    return [Form(zip(COMMON, vals)) for vals in zip(*hs, strict=True)]


def anchors(isolated=False):
    if isolated:
        return [tuple(int(i in mask) for i in range(15))
                for mask in [(0, 3, 4), (0, 7, 8), (1, 2), (0, 3, 4, 5, 6)]]
    return [(1,)*5+(0,)*10, (1,)+(0,)*6+(1, 1)+(0,)*6]


def parts(r, isolated=False):
    u = (r[3]+r[4])/2
    b = (r[5]+r[6])/2
    weights = (u-b, 1-u, (r[1]+r[2])/2, b) if isolated else (u, 1-u)
    assert min(weights) >= 0
    axes = zip(*anchors(isolated), strict=True)
    residual = tuple(x-scan_cone.dot(weights, a) for x, a in zip(r, axes, strict=True))
    return weights, residual


def payments(band, table):
    _, _, L, H, mass, Y, delta = vp.split(band, 10)
    E = domain(band)
    R = rays()
    isolated = len(table['H'][0]) == 4
    weights, residual = zip(*(parts(r, isolated) for r in R), strict=True)
    short = 10*(delta[5]+delta[6])
    all_u = 10*(delta[3]+delta[4])
    features = mass+[all_u-short, 20*delta[0]-all_u, 10*(delta[1]+delta[2]), short]
    J = [[vp.linear(r, row) for row in H] for r in R]
    for (i, j), terms in zip(powers(range(67), 2), table['G'], strict=True):
        a = scan_cone.dot(weights[i], table['H'][j])
        b = scan_cone.dot(weights[j], table['H'][i])
        cost = vp.linear(R[i], J[j])+vp.linear(R[j], J[i])
        yield vp.signed(cost*Q(1, 2)-(a+b)*Q(1, 2)*Y[0], terms, E)
    for index, (price, terms) in enumerate(table['B']):
        i, k = divmod(index, 67)
        bound = vp.linear(price, features) if isinstance(price, tuple) else price*Y[0]
        yield vp.signed(vp.linear(residual[k], L[i])-bound, terms, E)


def verify(tests):
    edges = zm.base.fourth_run_profile.graph()
    columns = [[] for _ in range(780)]
    for t, (_, _, z) in enumerate(edges):
        for k, w in enumerate(z):
            if w:
                columns[k].append((t, w))
    count = 0
    for f in tests:
        den = lcm(*(x.denominator for x in f.values()))
        val = [0]*len(edges)
        for k, x in f.items():
            if x:
                c = int(x*den)
                for t, w in columns[k]:
                    val[t] += c*w
        assert potentials([(i, j, c) for (i, j, _), c in zip(edges, val, strict=True)]), count
        count += 1
    print(count, 'supports,', count*len(edges), 'arc tests', flush=True)


if __name__ == '__main__':
    for band, table in prices().items():
        print(band, flush=True)
        verify(payments(band, table))
