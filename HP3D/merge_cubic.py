"""Cubic sufficient test using joint mergers and six additional sheet terms."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as powers
from pathlib import Path

import dense_quintic
import fourth_run_profile

if not __debug__:
    raise RuntimeError('Enable assertions')

FILE = Path(__file__).with_name('merge_cubic_weights.txt')
LIMIT = Q(271, 1000)


def slacks(z):
    h, x, g, r, v = z[:5]
    for i, j in ((0, 286), (286, 0)):
        n, m, u, w = z[i+29], z[j+29], z[i+61], z[j+61]
        S = r-g-v+z[i+27]
        yield from (S-n+m, S+n-m, S+v-u-w, u-n+m, r-u,
                    z[i+39]+z[i+40]+w-v, z[i+64]+S-u)
        for eq in (z[i+66]+n-u-g+x+v, z[i+67]-n+u, z[i+68]+x-h):
            yield eq
            yield -eq


def local():
    edges = fourth_run_profile.graph()
    rows = [tuple(slacks(z)) for a, b, z in edges]
    for k, weights in enumerate(zip(*rows, strict=True)):
        costs = [(a, b, w) for (a, b, _), w in zip(edges, weights)]
        dist = [0]*784
        for _ in dist:
            old = dist.copy()
            for a, b, c in costs:
                dist[b] = min(dist[b], dist[a]+c)
            if old == dist:
                break
        assert all(dist[b] <= dist[a]+c for a, b, c in costs), k
    print(len(rows[0]), 'inequalities on', len(rows), 'arcs')


def point(z):
    h, x, g, r, v = z[:5]
    (n, u), (m, w) = sorted([(z[29], z[61]), (z[315], z[347])], reverse=True)
    d = n-m
    a = min(u-d, w)
    b, c = u-d-a, w-a
    e = m-a-b-c
    return (h-g-r, r-Q(v, 2), g-x-v, v-Q(h, 8), x-n, d, e, a, b, c,
            max(0, u+w-v-d), max(0, v-u-w))


def unpack(q):
    y, z, f, l, p, d, e, a, b, c, j, o = q
    m, u, w = e+a+b+c, d+a+b, a+c
    n = d+m
    x = p+n
    h = Q(16*(y+z+f+x)+24*l, 13)
    v = l+h/8
    r = z+v/2
    g = f+x+v
    return h, g, r, v, x, n, m, u, w, d+j, o


def forms(q):
    h, g, r, v, x, n, m, u, w, J, o = unpack(q)
    A = dense_quintic.target(h, g, r, x+v)
    return (g-r-x, A-(744*h-138*g-145*r)/200, A-(720*h-75*g-112*r)/200,
            J+v-u-w, o+u+w-v, v-J-o, 2*m-n, r-u, r-w)


def value(q):
    h, g, r, v, x, n, m, u, w, J, o = unpack(q)
    mu = g+v
    t, B = mu-r, h-mu
    A = dense_quintic.target(h, g, r, x+v)
    out = (Q(7, 2)*h+g-A)*h*h-7*x*mu*h
    out += t*(n*m+u*w)+Q(1, 2)*(Q(19, 25)*t-Q(361, 2500)*h)*(n*n+m*m+n*m)
    for a, b, i, j in ((n, m, u, w), (m, n, w, u)):
        p = x-a
        out += Q(9, 4)*p*(t*h+mu*J+B*j)-mu*(p+i)*h
        out += ((B-r+J)*b+B*(j+o))*(Q(153, 50)*a+i)
        out += Q(5, 4)*(g-r-a)*j*(a-i)
        out += j*((h-x)*(g-v-x)-mu*(a-i))
    return out


def verify():
    basis = [[int(i == j) for i in range(12)] for j in range(12)]
    cols = [forms(row) for row in basis]
    def mixed(a, b, c):
        # Every degree-three normalized coefficient is a polarization.
        def eval_at(*indices):
            return value([indices.count(k) for k in range(12)])
        full = eval_at(a, b, c)+eval_at(a)+eval_at(b)+eval_at(c)
        return (full-eval_at(a, b)-eval_at(a, c)-eval_at(b, c))/6
    residual = {k: mixed(*k) for k in powers(range(12), 3)}
    pairs = list(powers(range(12), 2))
    seen = set()
    for line in FILE.read_text().splitlines():
        i, j, m = map(int, line.split())
        assert 0 <= i < len(pairs) and 0 <= j < 9 and m > 0 and (i, j) not in seen
        seen.add((i, j))
        for k, col in enumerate(cols):
            key = tuple(sorted((*pairs[i], k)))
            residual[key] -= Q(key.count(k)*m, 3*10**10)*col[j]
    low = min(residual.values())
    assert low > Q(1, 10000)
    print(len(seen), 'weights,', len(residual), 'coefficients, minimum', low)


if __name__ == '__main__':
    local()
    verify()
