"""A ten-variable lower polynomial on the dense end of the 33-offer test."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement as powers, product
from math import prod, comb
from pathlib import Path

import fourth_run_profile
import window_sheet

FILE = Path(__file__).with_name('dense_quintic_weights.txt')
SCALE = 10**10
EPS = Q(1, 100000)
if not __debug__:
    raise RuntimeError('Enable assertions')


def point(z):
    h, x, g, r, v = z[:5]
    return (h-g-r, r, g-x-v, v, *(z[j+k] for k in (0, 286) for j in (30, 42, 26)))


def unpack(q):
    b, r, f, v, a, c, d, i, j, k = q
    x = Q(a+c+d+i+j+k, 2)
    l = x+v
    g = f+l
    return b+g+r, g, r, l, v, x


def target(h, g, r, l):
    return Q(3, 4)*(5*h-Q(1, 2)*g-Q(3, 4)*(r+l)-Q(1, 5876)*(57*l-69*r-12*g))+EPS*h


def forms(q):
    h, g, r, l, v, x = unpack(q)
    b, _, _, _, a, c, d, i, j, k = q
    A = target(h, g, r, l)
    M = 709*h-57*g-122*r
    J = 720*h-45*g-238*r-Q(167*(h-g), 2)
    return (h-g-v, 2*r-v, d+v-c, k+v-j, v+a+c-i-j, v+i+j-a-c,
            d+a+c-k-i-j, k+i+j-d-a-c, g-Q(22*h, 25), h-g,
            A-Q(M, 200), A-Q(167*M+140*J, 307*200))


def value(q):
    h, g, r, l, v, x = unpack(q)
    mu = g+v
    e, t, C = h-mu-r, mu-r, r-2*v
    h2, h3, h4 = h**2, h**3, h**4
    out = (Q(7*h, 2)+g-target(h, g, r, l))*h4-7*mu*x*h3
    n0, n1 = q[4]+q[5], q[7]+q[8]
    out += Q(t*t*(n0*n0+n0*n1+n1*n1)*h, 2)
    for i, j in ((4, 7), (7, 4)):
        s, w, p = q[i:i+3]
        z, u, pp = q[j:j+3]
        n, m = s+w, z+u
        y = g-r-n
        out += (-mu*(p+v)+Q(9*p*t+(9*n+5*s)*(r-v), 4))*h3
        out += Q(t*((n+s)*m+s*z+w*u)*h2, 2)
        out += Q(e*m*(7*n*h2-(2*n+s)*m*h-mu*n*(2*n+m)), 2)
        out += Q(y*u*((12*h2-6*m*h-4*mu*n-2*mu*m)*s+5*(w-v)*h2), 4)
        out += Q(m*(mu*p-(mu-C)*w)*h2, 2)
        out += Q((2*C*y*m*(p+pp)+p*p*(r*r-4*r*v))*h, 4)
    return out


def slacks(z):
    h, x, g, r, v, T, _, Y = z[:8]
    a = T-g+2*r
    yield from (h-g-r, g-x-v, h-g-v, 2*r-v, h-g+Y-2*r, z[23]+2*a-Y, r-a-z[300])
    for offset in (0, 286):
        def f(j):
            return z[j+offset]
        n, w, p = f(29), f(42), f(26)
        u, B = f(28)-p, g+v-f(27)
        for eq in (f(24)-x, f(25)-g-v, n+p-x, n-f(30)-w, f(32)+f(31)-g-v,
                   f(33)+B+g+v-h, f(41)+g+v-h, f(43)+n+f(31)-g,
                   f(51)+f(52)-p, f(53)-p, f(54)-f(51), f(55)-f(52),
                   f(60)+u-w, f(61)-u):
            yield eq
            yield -eq
        yield from (u, v-u, r-B, B-r+v, B-f(31), f(31)-B+v-u,
                    w-f(52), f(52)+v-w, v+n-z[315-offset])


def local():
    edges = fourth_run_profile.graph()
    tab = [tuple(slacks(z)) for i, j, z in edges]
    for k, col in enumerate(zip(*tab, strict=True)):
        costs = [(i, j, c) for (i, j, z), c in zip(edges, col)]
        p = [0]*784
        for _ in p:
            prev = p.copy()
            for i, j, c in costs:
                if p[j] > p[i]+c:
                    p[j] = p[i]+c
            if prev == p:
                break
        assert all(p[j] <= p[i]+c for i, j, c in costs), k
    print(len(tab[0]), 'local inequalities,', len(edges)*len(tab[0]), 'arc checks')


@cache
def sample(key):
    return value([key.count(i) for i in range(10)])


def coefficient(beta):
    # Normalized coefficient by the fifth mixed difference at zero.
    counts = sorted(Counter(beta).items())
    ans = 0
    for sub in product(*(range(n+1) for i, n in counts)):
        key = tuple(i for (i, _), k in zip(counts, sub) for _ in range(k))
        mult = prod(comb(n, k) for (_, n), k in zip(counts, sub))
        ans += (-1)**(5-len(key))*mult*sample(key)
    return ans/120


def verify():
    costs = {k: coefficient(k) for k in powers(range(10), 5)}
    rows = list(powers(range(10), 4))
    cols = [forms([int(i == j) for j in range(10)]) for i in range(10)]
    n = 0
    seen = set()
    for row in FILE.read_text().splitlines():
        a, b, weight = map(int, row.split())
        assert 0 <= a < len(rows) and 0 <= b < len(cols[0]) and weight > 0
        assert (a, b) not in seen
        seen.add((a, b))
        for i, column in enumerate(cols):
            beta = tuple(sorted((*rows[a], i)))
            costs[beta] -= Q(weight*beta.count(i), 5*SCALE)*column[b]
        n += 1
    assert min(costs.values()) > Q(1, 1000)
    print(n, 'weights,', len(costs), 'quintics, minimum', min(costs.values()))


if __name__ == '__main__':
    local()
    verify()
