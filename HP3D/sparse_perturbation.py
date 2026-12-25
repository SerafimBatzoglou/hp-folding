"""Extend the ten-coordinate certificates to unrestricted sparse matching."""
from collections import defaultdict
from fractions import Fraction as F
from math import lcm

from dense_quintic_checks import Poly, var
import zero_match as zm
from zero_match import base, six

if not __debug__:
    raise RuntimeError('Enable assertions')

CAP = F(1, 200000)
FIRST = (4, 4, 4, 4, 5, F(52, 5))
MARGINS = tuple(F(n, 10**6) for n in (145, 141, 1096, 234, 236, 168))
FORM_IDS = (0, 12, 13, 8, 9, 10, 11, 33, 34, 35, 36, 37)


def decompose(z, band):
    h, x, g, r, v = z[:5]
    def side(i):
        n, u, j, I, d, S = base.observed(z, i)
        return (n, j, d, z[i+187], z[i+199], z[i+203]), (S, u, I-j, r-S-z[i+31])
    left, a = side(0)
    right, c = side(286)
    r0 = r-F(1, 2)*(a[0]+c[0])
    m = [F(1, 2)*(k+l) for k, l in zip(left, right)]
    b = band[1]
    p = (h-g/b, r0/b, (g-x-r0-m[0])/b,
         *((i+2)*(m[i]-m[i+1])/b for i in range(5)), 7*m[-1]/b, (x-sum(m))/b)
    diff = (v, *(u for pair in zip(a, c) for u in pair), *(k-l for k, l in zip(left, right)))
    return (*p, *diff)


def construct(t, band):
    v, S, T, u, w, B, D, gap, gap2 = t[10:19]
    h, x, g, M, *means = zm.features(t[:10], band)
    R = M+F(1, 2)*(S+T)
    q = [h-g-R, R-F(1, 2)*v, g-x-v, v]
    tails = []
    for sign, s, xu, xx, loss in ((1, S, u, B, gap), (-1, T, w, D, gap2)):
        N = [a+F(sign, 2)*b for a, b in zip(means, t[19:], strict=True)]
        n, j, d, a, b, c = N
        q.extend([n-j-xx, xx, xu-xx, j-d, d-a, x-sum(N), s])
        tails.append([R-s-loss, a-b, b-c, c])
    q.extend(y for pair in zip(*tails, strict=True) for y in pair)
    return q, (h, x, g, R, *(a+F(1, 2)*b for a, b in zip(means, t[19:], strict=True)))


def expansion(band, table):
    """Return the supported pure cubic less deductions, and the full flow part."""
    rows, sub = table
    units = [tuple(F(i == j) for i in range(25)) for j in range(25)]
    t = [var(i) for i in range(25)]
    p = t[:10]
    def vec(rows):
        return [sum((q*x for q, x in zip(t, l, strict=True) if x), Poly())
                for l in zip(*rows, strict=True)]
    Q, Y = zip(*(construct(u, band) for u in units), strict=True)
    q, y = vec(Q), vec(Y)
    L = vec([[row[i] for i in FORM_IDS] for row in (six.forms(a, band) for a in Q)])+p
    z = [var(25+j) for j in range(780)]
    pure = six.pure(q, band)
    for (i, j), (w, _) in zip(zm.PAIRS, rows, strict=True):
        pure += p[i]*p[j]*sum((a*b for a, b in zip(w, y, strict=True) if a), Poly())
    for k, w, l in sub:
        factor = L[l[0]]*L[l[1]] if len(l) == 2 else sum(
            (a*b for a, b in zip(p, l, strict=True) if b), Poly())**2
        pure -= w*L[k]*factor
    aux = six.auxiliary(q, z, band)
    return {k: v for k, v in pure.items() if v}, {k: v for k, v in aux.items() if v}


def estimate(pure, aux):
    first = defaultdict(int)
    flow = [defaultdict(int) for _ in range(10)]
    high = 0
    for (i, j, k), val in pure.items():
        assert k < 25
        if k < 10:
            continue
        if j >= 10:
            high += abs(val)
        elif val < 0 or k >= 19:
            first[i, j] += abs(val)*F(1+int(i == j), 2)
    for (i, j, k), val in aux.items():
        assert j < 25 <= k < 805
        if j < 10:
            continue
        if i >= 10:
            high += abs(val)
        elif val < 0 or j >= 19:
            flow[i][k-25] += abs(val)
    return max(first.values()), high, flow


def verify():
    edges = base.fourth_run_profile.graph()
    def check(row):
        den = lcm(*(x.denominator for x in row.values()))
        terms = [(i, int(v*den)) for i, v in row.items()]
        assert zm.potentials([(a, b, sum(w*z[i] for i, w in terms)) for a, b, z in edges])
    def local(z):
        t = decompose(z, zm.BANDS[0])
        for i in range(11, 25):
            yield z[4]-t[i]
            yield t[i]+(z[4] if i >= 19 else 0)
    for col in zip(*(local(z) for _, _, z in edges), strict=True):
        assert zm.potentials([(a, b, v) for (a, b, _), v in zip(edges, col, strict=True)])
    for idx, (band, table) in enumerate(zm.read().items()):
        pure, aux = expansion(band, table)
        first, high, flow = estimate(pure, aux)
        assert first < FIRST[idx] and high < 1100
        for row in flow:
            cost = base.Form(row)*(-1)+base.Form({0: 13})
            check(cost)
        for row in zm.costs(band, table[0]):
            check(base.Form(row)+base.Form({4: 10}))
        gap = MARGINS[idx]-(10+FIRST[idx]+13+1100*CAP)*CAP
        assert gap > 0
        print(band, 'linear', float(first), 'higher', float(high), 'margin', gap, flush=True)
    print((28+65*len(zm.BANDS))*len(edges), 'arc tests')


if __name__ == '__main__':
    verify()
