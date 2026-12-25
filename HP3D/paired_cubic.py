"""Exact supports and coefficient test in the two scan coordinates of PAIRED_CUBIC."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement as powers
from math import lcm
from pathlib import Path

import core_band
from dense_quintic import target
import fourth_run_profile
from long_cubic import BANDS, constants, slot
from slot_cubic import dot, potentials

if not __debug__:
    raise RuntimeError('Enable assertions')

FILE = Path(__file__).with_name('paired_cubic_weights.txt')
CUT = F(3, 40)
SCALE = 10**12
COMMON = (*range(9), 23, 300, 301)


@cache
def layout(more):
    """Additional counts are appended in scan pairs, in both q and the flow prices."""
    n = 18+2*len(more)
    pairs = list(powers(range(n), 2))
    swap = (*range(4), *range(11, 18), *range(4, 11), *(i ^ 1 for i in range(18, n)))
    units = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    return n, pairs, swap, units


def read(path=FILE, *, minimum=CUT, bands=BANDS, extra_forms=0, more=()):
    n, pairs, _, _ = layout(more)
    width, count = n-1, 23+extra_forms+n
    data = {}
    for line in path.read_text().splitlines():
        kind, *items = line.split()
        if kind == '@':
            lo, hi, cut = map(F, items)
            want = minimum[lo, hi] if isinstance(minimum, dict) else minimum
            assert (lo, hi) not in data and cut == want
            data[lo, hi] = [], [], []
            continue
        supports, linear, squares = data[lo, hi]
        a = list(map(int, items))
        if kind == 'F':
            assert len(a) >= width and len(a) % 2
            price = tuple(F(v, SCALE) for v in a[:width])
            extra = tuple((j, F(v, SCALE)) for j, v in zip(a[width::2], a[n::2], strict=True))
            assert all(0 <= j < 41 and v > 0 for j, v in extra)
            supports.append((price, extra))
        elif kind == 'P':
            i, j, k, v = a
            assert 0 <= i <= j <= k < count and v >= 0
            linear.append(((i, j), k, F(v, SCALE)))
        elif kind in ('L', 'E'):
            i, *idx, v = a
            assert 0 <= i < len(pairs)
            if kind == 'L':
                assert len(idx) == 1 and 0 <= idx[0] < 23+extra_forms and v >= 0
            else:
                assert not idx
            linear.append((i, idx[0] if idx else count, F(v, SCALE)))
        else:
            assert kind == 'S'
            j, v, *vec = a
            assert 0 <= j < count and v >= 0 and len(vec) == n
            squares.append((j, F(v, SCALE*10**8), vec))
    assert tuple(data) == bands and all(len(rows) == len(pairs) for rows, _, _ in data.values())
    return data


def point(z, cut=CUT):
    h, x, g, r, v = z[:5]
    def part(i):
        n, u, j, I, d, S = observed(z, i)
        b = I-j
        a = u-b
        return n-I, b, a, j-a, d, x-n-j-d, S
    return (h-g-r, r-F(v, 2), g-x-v, v-cut*h, *part(0), *part(286))


def observed(z, i):
    return (z[i+29], z[i+61], z[i+52], z[i+42], z[i+71], z[3]-z[2]-z[4]+z[i+27])


def state(q, cut=CUT):
    def part(start):
        s, b, a, t, d, y, S = q[start:start+7]
        j, p = a+t, a+t+d+y
        I = j+b
        return p, s+I, a+b, j, I, d, S
    left, right = part(4), part(11)
    x = F(1, 2)*(sum(left[:2])+sum(right[:2]))
    h = (sum(q[:3])+F(3, 2)*q[3]+x)*(1/(1-F(3, 2)*cut))
    v = q[3]+cut*h
    return h, x, q[2]+x+v, q[1]+F(1, 2)*v, v, left, right


def feature(q, cut=CUT):
    h, x, g, r, v, left, right = state(q, cut)
    return h, x, g, r, v, *left[1:], *right[1:]


def forms(q, band, cut=CUT, cap=F(1, 10)):
    lo, hi = band
    h, x, g, r, v, n, u, j, I, d, S, m, w, k, J, e, T = feature(q, cut)
    a = target(h, g, r, x+v)
    return (h-g-v, g-r-x, 2*m-n, 2*n-m, r-u, r-w, v-u, v-w,
            a-(744*h-138*g-145*r)/200, a-(720*h-75*g-112*r)/200,
            a-(149*h+50*g-60*x)/50, a-(35*h+12*g-9*x)/12,
            g-lo*h, hi*h-g, cap*h-v, r-S, r-T, S+v-u-w, T+v-u-w, v-S, v-T, j-d, k-e,
            *q, 2*(n+j+d+q[9]-x))


def conditions(z, band, cut=CUT, cap=F(1, 10)):
    h, x, g, r, v = z[:5]
    a = target(h, g, r, x+v)
    return (*(line-a for line in core_band.affine(z)), v-cap*h, cut*h-v,
            band[0]*h-g, g-band[1]*h)


def pure(q, band):
    h, x, g, r, v, left, right = state(q)
    mu, B, t = g+v, h-g-v, g+v-r
    K = constants(CUT, band)[2]
    out = (F(7, 2)*h+g-target(h, g, r, x+v))*h*h-7*x*mu*h
    for (p, n, u, j, I, _, S), (_, m, w, _, J, _, T) in ((left, right), (right, left)):
        s = n-I
        out += (F(9, 4)*p*(t+T)-mu*(p+u))*h
        out += F(1, 2)*t*((n+s)*m+s*(m-J)+I*J)
        out += (B-r+S)*m*(K*n+u)
        out += (F(19, 50)*t-F(361, 5000)*h)*(n*n+F(1, 2)*n*m)
        out += w*((h-x)*(g-v-x)-mu*(n-u))+F(1, 2)*m*mu*(p-j)
    return out


def auxiliary(q, z, band):
    h, x, g, r, v, left, right = state(q)
    mu, B = g+v, h-g-v
    alpha, beta, K, _ = constants(CUT, band)
    out = 0
    for i, a, b in ((0, left, right), (286, right, left)):
        p, n, u, j, I, d, S = a
        pp, m, w, k, J, e, T = b
        s, ell = n-I, p-j
        def f(l):
            return z[i+l]
        def other(l):
            return z[286-i+l]
        safe = z[2]-f(29)-f(31)
        out += F(9, 4)*p*B*other(64)+h*(F(9, 4)*n+F(5, 4)*s)*other(31)
        out += slot(f, h, pp+m, g, r, v, S, (m, w, T, k, J), alpha, beta)
        out += B*(other(39)+other(40))*(K*n+u)
        out += ell*(h*other(62)+B*other(63))+F(1, 4)*ell*(pp-k)*f(56)
        out += F(1, 2)*m*other(31)*j+F(1, 4)*ell*k*safe
        out += F(1, 8)*ell**2*(F(16, 25)*other(57)-F(64, 625)*z[0])
        out += F(5, 4)*((j-d)*(h*other(65)+mu*other(75)+(v+n)*other(76))
                          +d*(h*(other(80)+other(77))+mu*other(78)+(v+n)*(other(79)+other(82)))
                          +(ell-d)*(h*other(83)+(v+n)*other(85))+f(36)*(B-r+S)*k)
        out += J*((K-F(1, 2))*s+F(5, 4)*(I-u))*safe
    return out


class Form(dict):
    """Linear forms on arc labels, indexed by the original mask numbers."""
    def __add__(self, other):
        f = Form(self)
        if other:
            for i, v in other.items():
                f[i] = f.get(i, 0)+v
        return f

    __radd__ = __add__

    def __mul__(self, k):
        return Form({i: k*v for i, v in self.items() if k and v})

    __rmul__ = __mul__

    def __sub__(self, rhs):
        return self+rhs*(-1)


def supports(band, rows, *, auxiliary=auxiliary, cut=CUT, cap=F(1, 10), more=(), tests_at=conditions):
    _, pairs, _, units = layout(more)
    z = [Form({k: 1}) for k in range(780)]
    y = (*z[:5], *observed(z, 0), *observed(z, 286), *(z[k+i] for k in more for i in (0, 286)))
    costs = [tests_at([int(i == j) for j in range(780)], band, cut, cap) for i in COMMON]
    tests = [Form(zip(COMMON, vals)) for vals in zip(*costs, strict=True)]
    diag = [auxiliary(q, z, band) for q in units]
    for (i, j), (price, extra) in zip(pairs, rows, strict=True):
        if i == j:
            val = diag[i]
        else:
            q = tuple(a+b for a, b in zip(units[i], units[j]))
            val = auxiliary(q, z, band)-diag[i]-diag[j]
        val = val-dot(price, y)+sum(w*tests[k] for k, w in extra)
        den = lcm(*(v.denominator for v in val.values()))
        yield [(i, int(v*den)) for i, v in val.items() if v]


def graph(data, *, auxiliary=auxiliary, cut=CUT, cap=F(1, 10), extra=(), more=()):
    edges = fourth_run_profile.graph()
    for test in extra:
        assert potentials([(a, b, test(z)) for a, b, z in edges])
    for i in (0, 286):
        for sign in (1, -1):
            vals = [(a, b, sign*(z[1]-z[i+29]-z[i+52]-z[i+71]-z[i+73])) for a, b, z in edges]
            assert potentials(vals)
            assert potentials([(a, b, sign*(z[i+71]-z[i+72])) for a, b, z in edges])
        assert potentials([(a, b, z[i+52]-z[i+71]) for a, b, z in edges])
    for band, (rows, _, _) in data.items():
        tests = supports(band, rows, auxiliary=auxiliary, cut=cut, cap=cap, more=more)
        for k, row in enumerate(tests):
            costs = [(a, b, sum(v*z[t] for t, v in row)) for a, b, z in edges]
            assert potentials(costs), (band, k, layout(more)[1][k])
        print(band, len(rows), 'supports on', len(edges), 'arcs', flush=True)


def verify(band, table, *, pure=pure, feature=feature, forms=forms, cut=CUT, cap=F(1, 10), more=()):
    N, PAIRS, PI, UNITS = layout(more)
    rows, linear, squares = table
    @cache
    def sample(indices):
        return pure([indices.count(i) for i in range(N)], band)
    D = {}
    for i, j, k in powers(range(N), 3):
        a = sample((i, j, k))+sample((i,))+sample((j,))+sample((k,))
        D[i, j, k] = (a-sample((i, j))-sample((i, k))-sample((j, k)))/6
    def add(i, j, k, value):
        key = tuple(sorted((i, j, k)))
        D[key] += value*(1+int(i == j)+int(i == k))*(1+int(j == k))/6
    coords = [feature(q, cut) for q in UNITS]
    lines = [forms(q, band, cut, cap) for q in UNITS]
    for (i, j), (w, _) in zip(PAIRS, rows, strict=True):
        for k in range(N):
            add(i, j, k, dot(w, coords[k]))
    for p, t, weight in linear:
        if isinstance(p, tuple):
            # Three nonnegative forms, indexed before the signed equality.
            a, b = p
            for i, j in PAIRS:
                v = lines[i][a]*lines[j][b]
                if i != j:
                    v += lines[j][a]*lines[i][b]
                if v:
                    for k in range(N):
                        if lines[k][t]:
                            add(i, j, k, -weight*v*lines[k][t])
            continue
        for k in range(N):
            add(*PAIRS[p], k, -weight*lines[k][t])
    for t, weight, vec in squares:
        for i, j in PAIRS:
            c = -weight*vec[i]*vec[j]*(1 if i == j else 2)
            if c:
                for k in range(N):
                    if lines[k][t]:
                        add(i, j, k, c*lines[k][t])
    # The supported cubic is symmetric. Average the deductions with their reflections.
    low = min((v+D[tuple(sorted(PI[i] for i in key))])/2 for key, v in D.items())
    for i, (price, _) in enumerate(rows):
        pair = tuple(sorted(PI[k] for k in PAIRS[i]))
        tail = tuple(price[(k ^ 1)-1] for k in range(18, N))
        assert rows[PAIRS.index(pair)][0] == price[:5]+price[11:17]+price[5:11]+tail
    print(band, len(rows), len(linear), len(squares), 'minimum', low, float(low), flush=True)
    assert low > F(1, 10000)


if __name__ == '__main__':
    tables = read()
    for band, table in tables.items():
        verify(band, table)
    graph(tables)
