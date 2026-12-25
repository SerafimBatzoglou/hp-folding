"""Exact verification on the face of zero matched long gaps."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement as powers
from math import lcm
from pathlib import Path

import paired_cubic as base
import six_payments as six
from slot_cubic import dot, potentials

if not __debug__:
    raise RuntimeError('Enable assertions')

FILE = Path(__file__).with_name('zero_match_weights.txt')
BANDS = (six.joint.BANDS[0], *six.joint.BANDS[2:])
PAIRS = tuple(powers(range(10), 2))
UNITS = tuple(tuple(int(i == j) for i in range(10)) for j in range(10))
SCALE = 10**12


def read(path=FILE):
    data = {}
    for line in path.read_text().splitlines():
        typ, *entries = line.split()
        if typ == '@':
            l, b, v = map(F, entries)
            assert v == 0 and (l, b) not in data
            data[l, b] = rows, sub = [], []
            continue
        nums = tuple(map(int, entries))
        if typ == 'F':
            assert len(nums) >= 10 and len(nums) % 2 == 0
            weights = tuple(F(a, SCALE) for a in nums[:10])
            rest = tuple((k, F(a, SCALE)) for k, a in zip(nums[10::2], nums[11::2], strict=True))
            assert all(0 <= k < 41 and a >= 0 for k, a in rest)
            rows.append((weights, rest))
        elif typ == 'S':
            k, w, *u = nums
            assert 0 <= k < 22 and w >= 0 and len(u) == 10
            sub.append((k, F(w, SCALE*10**8), tuple(u)))
        else:
            if typ == 'L':
                p, k, w = nums
                assert 0 <= k < 12 and 0 <= p < 55
                i, j = PAIRS[p]
                i, j = i+12, j+12
            else:
                assert typ == 'P'
                i, j, k, w = nums
                assert 0 <= i <= j <= k < 22
            assert w >= 0
            sub.append((k, F(w, SCALE), (i, j)))
    assert tuple(data) == BANDS and all(len(rows) == 55 for rows, _ in data.values())
    return data


def lift(q, band):
    b = band[1]
    a = q[0]
    r, f = b*q[1], b*q[2]
    s, t, d, e, g, k = (b*q[i+2]/(i+1) for i in range(1, 7))
    y = b*q[9]
    n = s+t+d+e+g+k
    x = s+2*t+3*d+4*e+5*g+6*k+y
    G = x+f+r+n
    h = a+G/b
    scan = (s, 0, 0, t, d, y, 0)
    return (h-G-r, r, G-x, 0, *scan, *scan, r, r, e, e, g, g, k, k)


def features(q, band):
    fs = six.feature(lift(q, band), F(0))
    return tuple(fs[j] for j in (0, 1, 2, 3, 5, 7, 9, 19, 21, 23))


def forms(q, band):
    old = six.forms(lift(q, band), band)
    return (*(old[i] for i in (0, 12, 13, 8, 9, 10, 11, 33, 34, 35, 36, 37)), *q)


def coefficients(band, table):
    rows, sub = table
    @cache
    def value(t):
        q = tuple(t.count(i) for i in range(10))
        total = six.pure(lift(q, band), band)
        y = features(q, band)
        total += sum(q[i]*q[j]*dot(a, y) for (i, j), (a, _) in zip(PAIRS, rows, strict=True) if q[i]*q[j])
        L = forms(q, band)
        for k, w, ids in sub:
            if len(ids) == 2:
                total -= w*L[k]*L[ids[0]]*L[ids[1]]
            else:
                total -= w*L[k]*dot(ids, q)**2
        return total
    def coefficient(i, j, k):
        return (value((i, j, k))+value((i,))+value((j,))+value((k,))
                -value((i, j))-value((j, k))-value((i, k)))/6
    return {p: coefficient(*p) for p in powers(range(10), 3)}


def direct(z):
    return (*z[:4], *(z[k] for k in (29, 52, 71, 187, 199, 203)))


def costs(band, rows):
    z = [base.Form({k: 1}) for k in range(780)]
    y = direct(z)
    raw = [base.conditions([int(i == j) for j in range(780)], band, 0, F(1, 20))
           for i in base.COMMON]
    tests = [base.Form(zip(base.COMMON, vals)) for vals in zip(*raw, strict=True)]
    def flow(q):
        return six.auxiliary(lift(q, band), z, band)
    diag = [flow(q) for q in UNITS]
    for (i, j), (w, extra) in zip(PAIRS, rows, strict=True):
        val = diag[i] if i == j else flow(tuple(x+y for x, y in zip(UNITS[i], UNITS[j])))-diag[i]-diag[j]
        v = val-dot(w, y)+sum((a*tests[k] for k, a in extra), base.Form())
        yield {k: a for k, a in v.items() if a}


def identities(z):
    for i in (0, 286):
        n, u, j, I, d, S = base.observed(z, i)
        yield from (u, I-j, S, z[i+31]-z[3])
    for k in (29, 52, 71, 187, 199, 203):
        yield z[k]-z[k+286]


def verify():
    edges = [(a, b, z) for a, b, z in base.fourth_run_profile.graph() if not z[4]]
    for col in zip(*(identities(z) for _, _, z in edges), strict=True):
        for sign in (1, -1):
            assert potentials([(a, b, sign*x) for (a, b, _), x in zip(edges, col, strict=True)])
    for band, table in read().items():
        low = min(coefficients(band, table).values())
        print(band, low, float(low), flush=True)
        assert low > F(1, 10000)
        for j, row in enumerate(costs(band, table[0])):
            den = lcm(*(a.denominator for a in row.values()))
            terms = [(k, int(a*den)) for k, a in row.items()]
            assert potentials([(a, b, sum(w*z[k] for k, w in terms)) for a, b, z in edges]), (band, j)
        print('55 supports on', len(edges), 'arcs', flush=True)


if __name__ == '__main__':
    verify()
