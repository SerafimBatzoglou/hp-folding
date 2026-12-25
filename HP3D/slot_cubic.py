"""Three exact cubic certificates, using linear estimates for each quadratic monomial."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement as powers
from math import lcm
from pathlib import Path

import core_band
from dense_quintic import target
import fourth_run_profile

if not __debug__:
    raise RuntimeError('Enable assertions')

FILE = Path(__file__).with_name('slot_cubic_weights.txt')
EDGES = tuple(F(i, 1000) for i in (164, 270, 400, 612))
BASE = 10**12
PAIRS = list(powers(range(12), 2))
UNITS = [tuple(int(i == j) for j in range(12)) for i in range(12)]
SCAN = (27, 29, 31, 39, 40, 42, 61, 64)
USED = (*range(9), 23, 300, 301, *SCAN, *(i+286 for i in SCAN))


def read():
    tables = {}
    for line in FILE.read_text().splitlines():
        kind, *items = line.split()
        if kind == '@':
            lo = F(items[0])
            assert lo not in tables
            tables[lo] = [], [], []
            continue
        a = list(map(int, items))
        if kind == 'F':
            assert len(a) >= 11 and len(a) % 2 == 1
            y = [F(i, BASE) for i in a[:11]]
            extra = [(j, F(k, BASE)) for j, k in zip(a[11::2], a[12::2])]
            assert all(0 <= j < 42 and k > 0 for j, k in extra)
            tables[lo][0].append((y, extra))
        elif kind == 'L':
            i, j, k = a
            assert 0 <= i < 78 and 0 <= j < 33 and k > 0
            tables[lo][1].append((i, j, F(k, BASE)))
        else:
            assert kind == 'S'
            j, k, *v = a
            assert 0 <= j < 33 and k > 0 and len(v) == 12
            tables[lo][2].append((j, F(k, BASE*10**8), v))
    assert tuple(tables) == EDGES[:-1] and all(len(x[0]) == 78 for x in tables.values())
    return tables


def point(z):
    h, x, g, r, v = z[:5]
    (n, u, s), (m, w, t) = sorted(
        [(z[i+29], z[i+61], r-g-v+z[i+27]) for i in (0, 286)], reverse=True)
    d = n-m
    a = min(u-d, w)
    b, c = u-d-a, w-a
    return (h-g-r, r-F(v, 2), g-x-v, v-F(h, 10), x-n, d, m-a-b-c, a, b, c, s, t)


def feature(q):
    y, z, f, l, p, d, e, a, b, c, S, T = q
    m = e+a+b+c
    n, u, w = m+d, d+a+b, a+c
    x = p+n
    h = F(20*(y+z+f+x)+30*l, 17)
    v = l+h/10
    return h, x, f+x+v, z+v/2, v, n, m, u, w, S, T


def actual(z):
    h, x, g, r, v = z[:5]
    return h, x, g, r, v, z[29], z[315], z[61], z[347], r-g-v+z[27], r-g-v+z[313]


def forms(q, lo, hi):
    h, x, g, r, v, n, m, u, w, S, T = feature(q)
    a = target(h, g, r, x+v)
    return (*q, h, h-g-v, g-r-x, 2*m-n, r-u, r-w, v-u, v-w,
            a-(744*h-138*g-145*r)/200, a-(720*h-75*g-112*r)/200,
            a-(149*h+50*g-60*x)/50, a-(35*h+12*g-9*x)/12,
            g-lo*h, hi*h-g, h/8-v, r-S, r-T, S+v-u-w, T+v-u-w, v-S, v-T)


def bounds(z, lo, hi):
    h, x, g, r, v = z[:5]
    a = target(h, g, r, x+v)
    return (*(line-a for line in core_band.affine(z)), v-F(h, 8), F(h, 10)-v,
            (lo+F(1, 10))*h-g-v, lo*h-g, g-hi*h)


def factor(hi):
    return F(7, 2)-F(513, 2000)*(1+hi+F(1, 8))


def cubic(q, lo, hi):
    h, x, g, r, v, n, m, u, w, _, _ = feature(q)
    mu = g+v
    B, t = h-mu, mu-r
    K = factor(hi)
    a = lo+F(1, 10)
    L = F(4, 5)*(h-g-2*r-v/2)-F(4, 25)*h-v/32
    out = (F(7, 2)*h+g-target(h, g, r, x+v))*h*h-7*mu*x*h
    out += t*(n*m+u*w)+F(1, 2)*(F(19, 25)*t-F(361, 2500)*h)*(n*n+n*m+m*m)
    for i, j, b, c in ((n, m, u, w), (m, n, w, u)):
        p = x-i
        out += h*(F(9, 4)*p*t-mu*(p+b))
        out += i*(t*j/2+F(6, 5)*(g-r-i)*c)
        out += (B-r)*j*(K*i+b)+c*((h-x)*(g-x-v)-mu*(i-b))
        out += F(3, 4)*L*((v+p+a*i)*(x-j)+2*(v+p+2*a*i)*c+F(2, 3)*(v+a*p)*(j-c))
    return out


def auxiliary(q, z, hi):
    h, x, g, r, v, n, m, u, w, _, _ = feature(q)
    _, _, _, _, _, _, _, _, _, S, T = actual(z)
    B, t = h-g-v, g+v-r
    K = factor(hi)
    out = 0
    for i, j, a, b, c, d, R, V in ((0, 286, n, m, u, w, S, T), (286, 0, m, n, w, u, T, S)):
        out += F(9, 4)*((x-a)*(h*V+B*z[j+64])+h*a*z[j+31])
        out += (b*R+B*(z[j+39]+z[j+40]))*(K*a+c)
        out -= z[i+42]*(t*b/2+F(6, 5)*(g-r-a)*d)
        out += F(5, 4)*(g-r-a)*(a-c)*z[j+42]
    return out


def near(z):
    h, x, g, r, v = z[:5]
    for i in (0, 286):
        def f(j):
            return z[i+j]
        n, u = f(29), f(61)
        yield from (f(134)-v-x, f(137)+2*f(136)+2*f(173)-v-x+n, f(138)-n,
                    f(120)-h+g+2*r+v, f(122)-h+g+2*r, f(121)-f(120), f(123)-f(122),
                    f(147)-v-x+n, f(151)-v-x+n, f(148)+f(149)+f(150)-2*n,
                    f(152)+f(153)+f(154)-2*n, f(158)-v, f(162)-v,
                    f(159)+f(160)+f(161)-x+n, f(163)+f(164)+f(165)-x+n)
        for eq in (f(124)+f(125)-x+n, f(126)+f(127)-u, f(128)+f(129)-n+u):
            yield eq
            yield -eq


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def combination(i, j):
    return tuple(a+b for a, b in zip(UNITS[i], UNITS[j]))


def linear_rows(z, lo, hi, rows):
    y = actual(z)
    b = bounds(z, lo, hi)
    squares = [auxiliary(q, z, hi) for q in UNITS]
    for (i, j), (price, extra) in zip(PAIRS, rows, strict=True):
        value = squares[i] if i == j else auxiliary(combination(i, j), z, hi)-squares[i]-squares[j]
        yield value-dot(price, y)+sum(w*b[k] for k, w in extra)


def unit(i):
    z = [0]*780
    z[i] = 1
    return z


def potentials(costs):
    p = [0]*784
    for _ in p:
        old = list(p)
        for i, j, c in costs:
            if p[j] > p[i]+c:
                p[j] = p[i]+c
        if old == p:
            break
    return all(p[j] <= p[i]+c for i, j, c in costs)


def graph(tables):
    edges = fourth_run_profile.graph()
    for i, col in enumerate(zip(*(near(z) for a, b, z in edges), strict=True)):
        assert potentials([(a, b, c) for (a, b, _), c in zip(edges, col)]), i
    for lo, hi in zip(EDGES, EDGES[1:]):
        cols = [tuple(linear_rows(unit(i), lo, hi, tables[lo][0])) for i in USED]
        for k, row in enumerate(zip(*cols, strict=True)):
            den = lcm(*(x.denominator for x in row))
            coef = [int(x*den) for x in row]
            for flip in (False, True):
                idx = lambda i: i+286 if i in SCAN else i-286 if i-286 in SCAN else i
                group = [(idx(i) if flip else i, c) for i, c in zip(USED, coef) if c]
                costs = [(a, b, sum(c*z[t] for t, c in group)) for a, b, z in edges]
                assert potentials(costs), (lo, k, flip)
    print('42 local and 468 support tests on', len(edges), 'arcs')


def verify(lo, hi, table):
    rows, linear, squares = table
    @cache
    def sample(indices):
        return cubic([indices.count(i) for i in range(12)], lo, hi)
    D = {}
    for i, j, k in powers(range(12), 3):
        a = sample((i, j, k))+sample((i,))+sample((j,))+sample((k,))
        D[i, j, k] = (a-sample((i, j))-sample((i, k))-sample((j, k)))/6
    def add(i, j, k, value):
        key = tuple(sorted((i, j, k)))
        D[key] += value*(1+int(i == j)+int(i == k))*(1+int(j == k))/6
    coords = [feature(q) for q in UNITS]
    lines = [forms(q, lo, hi) for q in UNITS]
    for (i, j), (w, _) in zip(PAIRS, rows, strict=True):
        for k in range(12):
            add(i, j, k, dot(w, coords[k]))
    for p, t, weight in linear:
        for k in range(12):
            add(*PAIRS[p], k, -weight*lines[k][t])
    for t, weight, vec in squares:
        for i, j in PAIRS:
            c = -weight*vec[i]*vec[j]*(1 if i == j else 2)
            for k in range(12):
                add(i, j, k, c*lines[k][t])
    print(lo, len(rows), len(linear), len(squares), 'minimum', min(D.values()), flush=True)
    assert min(D.values()) > F(1, 10000)


if __name__ == '__main__':
    data = read()
    for a, b in zip(EDGES, EDGES[1:]):
        verify(a, b, data[a])
    graph(data)
