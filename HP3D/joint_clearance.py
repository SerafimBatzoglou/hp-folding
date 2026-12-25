"""Nine source estimates and a joint lower plane for the clear pair."""
from fractions import Fraction as F
from functools import cache
from math import lcm
from pathlib import Path

import clearance_overlap as co
import paired_cubic as base
from slot_cubic import dot, potentials

if not __debug__:
    raise RuntimeError('Enable assertions')

FILE = Path(__file__).with_name('joint_clearance_weights.txt')
BANDS = tuple((F(a, 1000), F(b, 1000)) for a, b in (
    (164, 187), (187, 205), (325, 350), (350, 400), (400, 470), (470, 550), (550, 612)))
CAP = F(1, 20)


@cache
def tables():
    lines = iter(FILE.read_text().splitlines())
    def take(kind):
        flag, *items = next(lines).split()
        assert flag == kind
        return list(map(int, items))
    out = {}
    for band in BANDS:
        flag, lo, hi = next(lines).split()
        assert flag == '@' and band == (F(lo), F(hi))
        supports = [tuple(F(k, 10**6) for k in take('M')) for _ in range(9)]
        assert all(len(row) == 12 for row in supports)
        pairs = []
        for _ in range(2):
            t, *row = take('B')
            assert len(row) == 5 and row[-1] >= 0
            weights = []
            for _ in range(10):
                w = take('W')
                costs = [(j, F(a, 10**9)) for j, a in zip(w[::2], w[1::2], strict=True)]
                assert all(0 <= j < 41 and a > 0 for j, a in costs)
                weights.append(costs)
            pairs.append((F(t, 100), tuple(F(k, 10**9) for k in row), weights))
        out[band] = supports, pairs
    assert next(lines, None) is None
    return out


def groups(f, band):
    """Source factors grouped by the other scan's run class, with coefficients."""
    a, b = band[0], 1-band[1]-CAP
    def s(*ks):
        return sum(f(k) for k in ks)
    return (
        F(3, 4)*(f(134)+a*f(135))+F(1, 2)*(f(173)+b*f(172)),
        F(3, 2)*(f(147)+a*s(148, 149, 150)+b*f(167))+F(1, 2)*(f(181)+b*(f(29)-f(61))),
        F(1, 2)*(f(158)+a*s(159, 160, 161)+b*s(167, 169)),
        F(3, 4)*(2*f(130)+f(131)+a*(2*f(132)+f(133)))+F(1, 2)*f(180),
        F(3, 4)*(2*s(136, 173)+f(137)+a*(s(138, 140, 142)+2*s(139, 141))
                 +b*(s(167, 168)+2*f(172))),
        F(3, 2)*(f(143)+a*s(144, 145, 146)+b*f(168)),
        F(3, 2)*(f(151)+a*s(152, 153, 154)+b*s(167, 168))+F(1, 2)*(f(181)+b*(f(29)-f(61))),
        F(1, 2)*(f(155)+a*s(156, 157)+b*f(168)),
        F(1, 2)*(f(162)+a*s(163, 164, 165)+b*s(166, 167, 168, 169)),
    )


def features(z, i):
    return (*z[:5], *base.observed(z, i), z[i+31])


def rows(band, i):
    supports, pairs = tables()[band]
    z = [base.Form({k: F(1)}) for k in range(780)]
    y = features(z, i)
    h, x, g, r, v = y[:5]
    for src, p in zip(groups(lambda k: z[i+k], band), supports, strict=True):
        yield src-dot(p, y)
    trials = [base.conditions([int(j == k) for j in range(780)], band, 0, CAP)
              for k in base.COMMON]
    costs = [base.Form(zip(base.COMMON, a)) for a in zip(*trials, strict=True)]
    for k, (t, p, weights) in enumerate(pairs):
        a = h-g-v-(2-k)*(g+v-z[i+27])+z[i+31]
        b = z[286-i+122+k]
        line = dot(p, (h, a, r, x+v, b))
        for j, ws in enumerate(weights):
            d = F(6*j-37, 40)
            chord = F(1, 2)*((t-d)*a+(t+d)*b)
            chord -= (t*t-d*d+F(9, 1600))/4*h
            yield chord-line+sum(w*costs[idx] for idx, w in ws)


def main_slots(q, z, i, band):
    """Cubic at arbitrary coordinates, including off the equality plane."""
    from four_prices import convert
    h, x, g, r, v, a, b = base.state(convert(q), F(0))
    if i:
        a, b = b, a
    p, n, u, j, I, d, S = a
    pp, m, w, k, J, e, T = b
    c = q[18+int(bool(i))]
    y = (h, x, g, r, v, n, u, j, I, d, S, c)
    src = groups(lambda l: z[i+l], band)
    coeff = (pp-k, w+k-J, J-w, pp-k, k, w+k-J, J-k, J-w, m-J)
    supports, pairs = tables()[band]
    val = 0
    for t, (_, row, _) in enumerate(pairs):
        A = h-g-v-(2-t)*(r-S)+c
        D = h-x-(3-t)*(m+v-w)-J
        price = dot(row, (h, A, r, x+v, D))
        off = 286-i
        rest = (z[off+122+t]-z[0]+z[1]+(3-t)*(z[off+29]+z[4]-z[off+61])+z[off+42])
        for l in (range(3) if t == 0 else range(3, 9)):
            val += coeff[l]*(price*src[l]+row[-1]*dot(supports[l], y)*rest)
    return val


def total(z, band):
    """All 132 prices at actual integer circulation totals."""
    import middle_gap
    assert max(base.conditions(z, band, 0, CAP)) <= 0
    h, x, g, r, v = z[:5]
    q = middle_gap.point(z, band)
    val = 0
    for i in (0, 286):
        a = (x-z[i+29], *base.observed(z, i))
        b = (x-z[315-i], *base.observed(z, 286-i))
        val += co.omitted(h, x, g, r, v, a, b, z[i+31], z[317-i], band, CAP)
        val += main_slots(q, z, i, band)
    return val


if __name__ == '__main__':
    graph = base.fourth_run_profile.graph()
    for band in BANDS:
        for i in (0, 286):
            for j, row in enumerate(rows(band, i)):
                scale = lcm(*(v.denominator for v in row.values()))
                items = [(k, int(scale*v)) for k, v in row.items() if v]
                assert potentials([(a, b, sum(c*z[k] for k, c in items))
                                   for a, b, z in graph]), (band, i, j)
            assert j == 28
        print(band, '58 checks on', len(graph), 'arcs', flush=True)
