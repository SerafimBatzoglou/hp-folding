"""Multiply out the mask groups and certificate. Check slacks on physical routes."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import factorial, prod
from random import Random

import dense_quintic as d
import shifted_bypass
import window_sheet
from window_sheet_checks import samples, column, charges


def poly(v):
    return v if isinstance(v, Poly) else Poly({(): v})


class Poly(dict):
    def __add__(self, rhs):
        out = Poly(self)
        for w, a in poly(rhs).items():
            out[w] = out.get(w, 0)+a
        return out

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.items()})

    def __sub__(self, rhs):
        return self+-poly(rhs)

    def __rsub__(self, lhs):
        return -self+lhs

    def __mul__(self, rhs):
        p = Poly()
        for a, x in self.items():
            for b, y in poly(rhs).items():
                key = tuple(sorted(a+b))
                p[key] = p.get(key, 0)+x*y
        return p

    __rmul__ = __mul__

    def __pow__(self, n):
        return prod([self]*n)


def var(i):
    return Poly({(i,): 1})


def groups():
    charges()
    raw = 0
    for i, j in [(0, 286), (286, 0)]:
        x, mu, p, q, D, n, a, c, b, e, l, r, f, w, y, k, J, P, K, H, A, U = (
            var(i+t) for t in (24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 39, 40, 41,
                                42, 43, 51, 52, 53, 54, 55, 60, 61))
        M, Q, m, s, C, B, L, R, W, Y, T = (
            var(j+t) for t in (25, 27, 29, 30, 31, 32, 39, 40, 42, 43, 53))
        raw += -28*x*M-8*D*M+18*p*Q+(18*n+10*a)*C
        raw += 4*b*((n+a)*m+a*s+w*W)+4*n*n*B*B
        raw += (e*m+f*(L+R))*(18*n+10*a+10*A+18*U-(8*n+4*a)*m-8*n*n*M-4*mu*n*m)
        raw += y*W*(24*a+10*A-12*a*m-8*n*a*M-4*mu*a*m)
        raw += 4*m*(M*K+C*H)+2*P*P*C*C+4*y*m*(P*C+c*T)
    raw += 4*var(29)*var(32)*var(315)*var(318)
    all_terms = Counter()
    for c, ids in window_sheet.terms():
        all_terms[tuple(sorted(ids))] += c
    for ids, c in raw.items():
        assert all_terms[ids] == c, (ids, c, all_terms[ids])
    assert all(c > 0 for k, c in all_terms.items() if k not in raw)
    print(len(raw), 'terms used,', len(all_terms)-len(raw), 'positive terms omitted')


def replay():
    b, R, D, v, a, w, p, A, W, P = [var(i) for i in range(10)]
    L = v+F(1, 2)*(a+w+p+A+W+P)
    G = D+L
    h = G+b+R
    mu = G+v
    price = F(15, 4)*h-F(3, 8)*G-F(9, 16)*(R+L)
    price += (12*G+69*R-57*L)*F(3, 23504)+F(1, 100000)*h
    X = (709*h-57*G-122*R)*F(1, 200)
    Y = (1273*h+77*G-476*R)*F(1, 400)
    slacks = [h-mu, 2*R-v, p+v-w, P+v-W, v+a+w-A-W, v+A+W-a-w,
              a+w+p-A-W-P, A+W+P-a-w-p, G-F(22, 25)*h, h-G,
              price-X, price-(167*X+140*Y)*F(1, 307)]
    t, C = mu-R, R-v-v
    n, m = a+w, A+W
    terms = (F(7, 2)*h+G-price)*h**4-7*mu*(L-v)*h**3
    terms += F(1, 2)*h*t*t*(n*n+n*m+m*m)
    for u, z, r, i, j, k in [(a, w, p, A, W, P), (A, W, P, a, w, p)]:
        f, g = u+z, i+j
        y = G-R-f
        terms += F(1, 4)*h**3*(-4*mu*(r+v)+9*r*t+(14*u+9*z)*(R-v))
        terms += F(1, 2)*t*h*h*((2*u+z)*g+u*i+z*j)
        terms += (b-v)*g*(F(7, 2)*f*h*h-(f+F(1, 2)*u)*g*h-mu*f*(f+F(1, 2)*g))
        terms += y*j*(3*h*h*u-F(3, 2)*g*h*u-mu*u*(f+F(1, 2)*g)+F(5, 4)*(z-v)*h*h)
        terms += F(1, 2)*g*h*h*(mu*(r-z)+C*z)
        terms += F(1, 2)*g*h*C*y*(r+k)+F(1, 4)*r*r*h*R*(R-4*v)
    def mult(key):
        return factorial(len(key))//prod(factorial(c) for c in Counter(key).values())
    indices = list(combinations_with_replacement(range(10), 4))
    for line in d.FILE.read_text().splitlines():
        i, j, weight = map(int, line.split())
        assert weight > 0
        key = indices[i]
        k = F(weight*mult(key), 10**10)
        for (id0,), c in slacks[j].items():
            beta = tuple(sorted((*key, id0)))
            terms[beta] = terms.get(beta, 0)-k*c
    assert len(terms) == 2002 and all(len(k) == 5 for k in terms)
    minimum = min(F(v, mult(k)) for k, v in terms.items())
    assert minimum > F(1, 1000)
    print('Independent polynomial multiplication, minimum', minimum)


def masks():
    rng = Random(297)
    words = samples()
    vert = {w: k for k, w in enumerate(sorted({s[:-1] for s in words}))}
    assert len(vert) == 3423 and len(words) == 10267
    arcs = []
    for path, (seq, off) in words.items():
        z = [0]*780
        gs = [1]*8+[c if c != 2 else rng.randint(2, 29) for c in seq]+[1]*8
        for side, (bits, _) in enumerate(shifted_bypass.masks(gs)):
            for i in [*range(10), *range(15, 20), *range(27, 32), 36, 37]:
                end = window_sheet.span(i)[1]
                z[column(side, i)] = bits[i][8+off+(end if side else 6-end)]
        pos = tuple(int(x[0] != 0) for x in path)
        last = path[-1]
        z[:6] = (1, int(last[0] == 2 and not last[1]), pos[-1],
                 int(pos[-2:] == (0, 1)), int(last[0] == 2 and bool(last[1])), int(all(pos[-3:])))
        z[7] = int(pos[-3:] == (1, 0, 1))
        z[23] = int(pos[-5:] == (1, 1, 0, 1, 1))
        z[300] = int(pos[-5:] == (1, 1, 1, 1, 0))
        arcs.append((vert[path[:-1]], vert[path[1:]], tuple(d.slacks(z))))
    for k in range(81):
        p = [0]*len(vert)
        for _ in p:
            prev = list(p)
            for i, j, row in arcs:
                if prev[j]+row[k] < p[i]:
                    p[i] = prev[j]+row[k]
            if p == prev:
                break
        assert all(p[i] <= row[k]+p[j] for i, j, row in arcs), k
    print(81*len(arcs), 'physical window checks')


def mixtures():
    from reservation_bound_checks import combine
    from pooled_prices import surplus
    rng = Random(2970)
    costly = 0
    for _ in range(300):
        z = combine({''.join(rng.choices('012', weights=[rng.randint(1, 10), 68,
                     rng.randint(4, 22)], k=120))+'1': rng.randint(1, 1000) for j in range(3)})
        h, x, g, r, v = z[:5]
        if 25*g < 22*h:
            continue
        assert surplus(z) >= h*d.EPS
        if 7*(x+v) <= 2*g:
            q = d.point(z)
            assert min(d.slacks(z)) >= 0
            assert d.unpack(q) == (h, g, r, x+v, v, x)
            assert d.value(q) <= h**4*(h*window_sheet.score(z)-d.target(h, g, r, x+v))
            costly += 1
    assert costly > 200
    print(costly, 'comparisons of the grouped bound with the original sheet')


if __name__ == '__main__':
    groups()
    replay()
    mixtures()
    masks()
