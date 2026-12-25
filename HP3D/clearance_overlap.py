"""Cubic prices for the 132 slot products, including overlap of blocked positions."""
from fractions import Fraction as F

import four_prices as fp
from fourth_run_profile import graph
from long_cubic import slot
from slot_cubic import potentials

if not __debug__:
    raise RuntimeError('Enable assertions')


def local(z, i):
    """All entries must sum to nonnegative numbers on every cycle."""
    h, x, g, r, v = z[:5]
    def f(k):
        return z[i+k]
    n, u, j, I, d, S = fp.base.observed(z, i)
    a = r-S
    c = f(31)
    O = f(39)+f(40)
    Q = 2*n-u-f(63)-g+x+a
    eq = (f(170)-I, f(171)-n+I, f(174)-a, f(175)-g-v-a,
          f(176)-v-a-n-c, f(177)-a-c, f(179)-u-j+I, f(121)-h+g+v+a-c)
    for t in eq:
        yield t
        yield -t
    yield f(120)-h+g+v+2*a-c
    yield g-x-a-n
    yield v-O
    yield f(134)-x-v
    yield 2*(f(136)+f(173))+f(137)-x+n-v
    for k in (0, 1):
        value = f(122+k)
        yield h-g-v-f(120+k)
        yield h-x-v-value
        yield value-h+g+(2-k)*r
        diff = value-h+x+(3-k)*(n+O-u)+I
        yield diff
        yield diff-(2-k)*Q


def pairs(h, x, g, r, v, c, S, m, w, J, lo, cut, *, xmin=F(49, 1000)):
    """New affine pair prices in one order, before the overlap credit."""
    U, V = 1-lo-cut, 1-xmin-cut
    def term(k):
        a = h-g-v-(2-k)*(r-S)+c
        b = h-x-(3-k)*(m+v-w)-J
        return U*b+V*(a-U*h)
    return term(0), term(1)


def omitted(h, x, g, r, v, a, b, c, C, band, cap):
    """Eight additional terms per scan. Each returned term is cubic."""
    lo, hi = band
    p, n, u, j, I, d, S = a
    pp, m, w, k, J, e, T = b
    L = max(0, 1-2*hi-2*cap)*max(0, 1-3*hi)
    H = max(0, 1-hi-2*cap)*max(0, 1-2*hi)
    A = r-T
    s = n-I
    v175, v176, v177 = g+v+A, v+m+C+A, A+C
    return (F(3, 4)*n*A*(H*(k+2*(J-k))+2*L*(w+k-J))
            +F(1, 2)*(L*(J-w)*(I*v176+s*v175)+H*(m-J)*(I*v176+s*v177))
            +F(1, 2)*c*fp.pair(h, g, r, v, u, S, lo)[1]*(w+k-J))


def flow(h, x, g, r, v, a, b, c, z, i, band, cut, cap, *, overlap=True, xmin=F(49, 1000)):
    """The main slots and their correction use at most one unlifted flow factor."""
    lo, hi = band
    p, n, u, j, I, d, S = a
    pp, m, w, k, J, e, T = b
    def f(l):
        return z[i+l]
    def other(l):
        return z[286-i+l]
    if overlap:
        pair = pairs(h, x, g, r, v, c, S, m, w, J, lo, cut, xmin=xmin)
    else:
        pair = fp.pair(h, g, r, v, u, S, lo)
    val = slot(f, h, pp+m, g, r, v, S, (m, w, T, k, J), lo+cut, 1-hi-cap, pair=pair)
    if overlap:
        C = z[4]-other(39)-other(40)
        Q = 2*other(29)-other(61)-other(63)+z[1]+z[4]-other(27)
        val += F(3, 4)*(1-lo-cut)*((pp-k)*(x+v)*(3*C+2*Q)+k*(p+v)*(2*C+Q))
    return val


def total(z, band, cut, cap, *, overlap=True):
    h, x, g, r, v = z[:5]
    lo, hi = band
    assert 0 <= cut <= cap <= fp.CAP and cut*h <= v <= cap*h
    assert F(41, 250)*h <= lo*h <= g <= hi*h <= F(153, 250)*h and x*1000 >= 49*h
    def scan(i):
        obs = fp.base.observed(z, i)
        return (x-obs[0], *obs)
    out = 0
    for i in (0, 286):
        a, b = scan(i), scan(286-i)
        c, C = z[i+31], z[317-i]
        out += omitted(h, x, g, r, v, a, b, c, C, band, cap)
        out += flow(h, x, g, r, v, a, b, c, z, i, band, cut, cap, overlap=overlap)
    return out


if __name__ == '__main__':
    edges = graph()
    for i in (0, 286):
        tests = list(zip(*(local(z, i) for _, _, z in edges), strict=True))
        for k, values in enumerate(tests):
            assert potentials([(a, b, w) for (a, b, _), w in zip(edges, values, strict=True)]), (i, k)
        print(len(tests), 'tests on', len(edges), 'arcs in scan', i)
