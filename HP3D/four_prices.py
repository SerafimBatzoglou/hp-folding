"""Keep the exact-four payment and bound the negative terms separately."""
from fractions import Fraction as F
from pathlib import Path

from dense_quintic import target
from long_cubic import slot
import paired_cubic as base

if not __debug__:
    raise RuntimeError('Enable assertions')

CAP = F(3, 40)
EDGES = tuple(F(i, 1000) for i in (164, 270, 350, 400, 612))
BANDS = tuple(zip(EDGES, EDGES[1:]))
CUTS = {b: F(1, 20) if b == BANDS[0] else F(1, 16) for b in BANDS}
FILE = Path(__file__).with_name('four_prices_weights.txt')


def convert(q):
    """Change the exact-two coordinate to the earlier I-u coordinate."""
    a = list(q)
    for k in (4, 11):
        a[k+3] = q[k+3]+q[k+4]-q[k+2]
    return a


def point(z, band, cut=None):
    q = list(base.point(z, CUTS[band] if cut is None else cut))
    for k in (4, 11):
        q[k+3] += q[k+2]-q[k+4]
    return tuple(q)


def feature(q, cut):
    return base.feature(convert(q), cut)


def forms(q, band, cut, cap=CAP):
    h, x, g, r, v, n, u, j, I, d, S, m, w, k, J, e, T = feature(q, cut)
    A = target(h, g, r, x+v)
    shared = base.forms(convert(q), band, cut, cap)
    return (*shared[:21], I-u, J-w, S+n-m, T+n-m, S-n+m, T-n+m, u-n+m, w-m+n,
            g-x-v-n+u, g-x-v-m+w, v-u+w+n-m, v-w+u+m-n,
            A-(543*(h-g)+F(347, 2)*r)/128, A-(443850*h-413500*g-213500*r)/100000,
            A-(205*h+9*g-157*r)/60, A-(49*h+6*g-37*r)/15, A-(311*h+41*g-216*r)/96,
            *q, shared[-1])


def cost(n, s, m, band, cut):
    return (1-band[0]-cut)*(n+F(1, 2)*s)*m+F(1, 4)*n*(n+F(1, 2)*m)


def pure(q, band, cut=None, cap=CAP):
    lo, hi = band
    cut = CUTS[band] if cut is None else cut
    h, x, g, r, v, left, right = base.state(convert(q), cut)
    mu, B, t = g+v, h-g-v, g+v-r
    out = (F(7, 2)*h+g-target(h, g, r, x+v))*h*h-7*x*mu*h
    for (p, n, u, j, I, d, S), (pp, m, w, k, J, e, T) in ((left, right), (right, left)):
        s = n-I
        out += (F(9, 4)*p*(t+T)-mu*(p+u))*h
        out += m*((B-r+S)*(F(7, 2)*n+u)-cost(n, s, m, band, cut))
        out -= J*s*hi*(F(3, 2)*m+(hi+cap)*(n+F(1, 2)*m))
        out += (F(19, 50)*t-F(361, 5000)*h)*(n*n+F(1, 2)*n*m)
        out += w*((h-x)*(g-v-x)-mu*(n-u))+F(1, 2)*m*mu*(p-j)
    return out


def pair(h, g, r, v, u, S, lo):
    theta = F(29, 40) if lo < F(27, 100) else F(27, 50) if lo < F(2, 5) else F(19, 50)
    def one(i):
        t = theta+F(3, 50)*i
        a = r+u-2*v+(1-i)*S
        return t*(2*(h-g-(2-i)*r)+a)-t*t*h-F(1, 8)*r-F(17, 400)*v
    return one(0), one(1)


def start_terms(h, a, b, c, other, mu, safe):
    p, n, u, j, I, d, S = a
    pp, m, w, k, J, e, T = b
    s = n-I
    return (h*(F(9, 4)*n+F(5, 4)*s)*other
            +F(1, 2)*(mu-c)*((n+s)*m+s*(m-J)+I*J)
            +F(1, 2)*m*other*j+F(1, 4)*(p-j)*k*safe
            +J*(3*s+F(5, 4)*(I-u))*safe)


def auxiliary(q, z, band, cut=None, *, starts=True, slots=True, center=F(8, 25)):
    lo, hi = band
    cut = CUTS[band] if cut is None else cut
    h, x, g, r, v, left, right = base.state(convert(q), cut)
    mu, B = g+v, h-g-v
    out = 0
    for i, a, b in ((0, left, right), (286, right, left)):
        p, n, u, j, I, d, S = a
        pp, m, w, k, J, e, T = b
        s, ell = n-I, p-j
        def f(l):
            return z[i+l]
        def other(l):
            return z[286-i+l]
        if starts:
            out += start_terms(h, a, b, f(31), other(31), z[2]+z[4], z[2]-f(29)-f(31))
        out += F(9, 4)*p*B*other(64)
        if slots:
            out += slot(f, h, pp+m, g, r, v, S, (m, w, T, k, J), lo+cut, 1-hi-CAP,
                        pair=pair(h, g, r, v, u, S, lo))
        out += (other(39)+other(40))*(B*(F(7, 2)*n+u)-cost(n, s, m, band, cut))
        out += ell*(h*other(62)+B*other(63))+F(1, 4)*ell*(pp-k)*f(56)
        out += F(1, 8)*ell**2*(2*center*other(57)-center**2*z[0])
        rate = n+r-S+u
        out += F(5, 4)*((j-d)*(h*other(65)+mu*other(75)+rate*other(76))
                          +d*(h*(other(80)+other(77))+mu*other(78)+rate*(other(79)+other(82)))
                          +(ell-d)*(h*other(83)+rate*other(85))+f(36)*(B-r+S)*k
                          +h*f(44)*(pp-k-e))
    return out


def local(z, i):
    h, x, g, r, v = z[:5]
    n, u, j, I, d, S = base.observed(z, i)
    m, w, *_ = base.observed(z, 286-i)
    return (z[i+69]-z[i+73], z[i+86]-n-r+S-u, z[i+120]-h+g+r+2*v-S-u,
            z[i+121]-h+g+2*v-u, v-u+w+n-m)


def read():
    return base.read(FILE, minimum=CUTS, bands=BANDS, extra_forms=15)


if __name__ == '__main__':
    tables = read()
    for band, table in tables.items():
        base.verify(band, table, pure=pure, feature=feature, forms=forms, cut=CUTS[band], cap=CAP)
    extra = [lambda z, i=i, j=j: local(z, i)[j] for i in (0, 286) for j in range(5)]
    for tau in sorted(set(CUTS.values())):
        subset = {b: t for b, t in tables.items() if CUTS[b] == tau}
        base.graph(subset, auxiliary=auxiliary, cut=tau, cap=CAP, extra=extra)
