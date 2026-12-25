"""Cubic lower estimate on the remaining match interval. See LONG_CUBIC.md."""
from fractions import Fraction as Q

from dense_quintic import target
import fourth_run_profile

if not __debug__:
    raise RuntimeError('Enable assertions')

TENTH = Q(1, 10)
BANDS = tuple(zip((Q(164, 1000), Q(27, 100), Q(2, 5)), (Q(27, 100), Q(2, 5), Q(612, 1000))))


def point(z, cut):
    """Return homogeneous coordinates and a scan orientation bit."""
    h, x, g, r, v = z[:5]
    scans = [(z[i+29], z[i+61], r-g-v+z[i+27], z[i+52], z[i+42]) for i in (0, 286)]
    flip = scans[1] > scans[0]
    (n, u, S, j, I), (m, w, T, k, J) = scans[::-1] if flip else scans
    d = n-m
    a = min(u-d, w)
    b, c = u-d-a, w-a
    return (h-g-r, r-Q(v, 2), g-x-v, v-cut*h, x-n-j, d, m-a-b-c,
            a, b, c, S, T, j, k, I, J), flip


def unpack(q, cut):
    y, z, f, l, ell, d, e, a, b, c, S, T, j, k, I, J = q
    m = e+a+b+c
    n, u, w = m+d, d+a+b, a+c
    x = n+j+ell
    h = (y+z+f+x+Q(3, 2)*l)/(1-Q(3, 2)*cut)
    v = l+cut*h
    return h, x, f+x+v, z+v/2, v, (n, u, S, j, I), (m, w, T, k, J)


def constants(cut, band):
    lo, hi = band
    size = Q(271, 1000)-cut
    return (lo+cut, 1-hi-TENTH, Q(7, 2)-Q(3, 2)*size*(1+hi+TENTH), Q(7, 4)-3*size)


def tangent(h, g, r, v, S, high):
    t = Q(53 if high else 43, 100)
    D = h-g-(1 if high else 2)*r
    return (2*D-(v-S))*t-t*t*h-(v-S)/40


def slot(f, h, x, g, r, v, S, other, alpha, beta, *, pair=None):
    m, w, T, k, J = other
    if pair is None:
        pair = tangent(h, g, r, v, S, False), tangent(h, g, r, v, S, True)
    L, H = pair
    def total(*idx):
        return sum(f(i) for i in idx)
    a0 = 2*f(130)+f(131)+alpha*(2*f(132)+f(133))
    b0 = f(134)+alpha*f(135)
    a1 = (2*total(136, 173)+f(137)+alpha*(total(138, 140, 142)+2*total(139, 141))
          +beta*(total(167, 168)+2*f(172)))
    a2 = f(143)+alpha*total(144, 145, 146)+beta*f(168)
    b2 = f(147)+alpha*total(148, 149, 150)+beta*f(167)
    a3 = f(151)+alpha*total(152, 153, 154)+beta*total(167, 168)
    a4 = f(155)+alpha*total(156, 157)+beta*f(168)
    b4 = f(158)+alpha*total(159, 160, 161)+beta*total(167, 169)
    a5 = f(162)+alpha*total(163, 164, 165)+beta*total(166, 167, 168, 169)
    a6 = f(180)
    b6 = f(173)+beta*f(172)
    a7 = f(181)+beta*(f(29)-f(61))
    out = Q(3, 4)*((x-m-k)*(H*a0+L*b0)+H*k*a1)
    out += Q(3, 2)*((w+k-J)*(L*b2+H*a2)+H*(J-k)*a3)
    out += Q(1, 2)*((J-w)*(L*b4+H*a4)+H*(m-J)*a5+(x-m-k)*(L*b6+H*a6)
                    +((J-k)*H+(w+k-J)*L)*a7)
    return out


def pure(q, cut, band):
    h, x, g, r, v, left, right = unpack(q, cut)
    alpha, beta, K, gamma = constants(cut, band)
    mu, t = g+v, g+v-r
    out = (Q(7, 2)*h+g-target(h, g, r, x+v))*h*h-7*mu*x*h
    for (n, u, S, j, I), (m, w, T, k, J) in ((left, right), (right, left)):
        p = x-n
        out += (Q(9, 4)*p*t-mu*(p+u))*h
        out += Q(1, 2)*t*(n*m+u*w)+n*(t*m/2+gamma*(g-r-n)*w)
        out += (h-mu-r)*m*(K*n+u)
        out += (Q(19, 50)*t-Q(361, 5000)*h)*(n*n+Q(1, 2)*n*m)
        out += w*((h-x)*(g-v-x)-mu*(n-u))+Q(1, 2)*m*mu*(p-j)
    return out


def linear(q, z, cut, band, flip=False):
    h, x, g, r, v, left, right = unpack(q, cut)
    alpha, beta, K, gamma = constants(cut, band)
    mu, t, B = g+v, g+v-r, h-g-v
    out = 0
    for side, (here, other) in enumerate(((left, right), (right, left))):
        n, u, S, j, I = here
        m, w, T, k, J = other
        p = x-n
        ell = p-j
        def f(i):
            return z[286*(side ^ flip)+i]
        def b(i):
            return z[286*(1-(side ^ flip))+i]
        loss = z[3]-z[2]-z[4]
        out += Q(9, 4)*(p*(h*(loss+b(27))+B*b(64))+h*n*b(31))
        out += slot(f, h, x, g, r, v, S, other, alpha, beta)
        out += (m*(loss+f(27))+B*(b(39)+b(40)))*(K*n+u)
        out -= f(42)*(t*m/2+gamma*(g-r-n)*w)
        out += Q(5, 4)*(g-r-n)*(n-u)*b(42)
        out += ell*(h*b(62)+B*b(63))+Q(1, 4)*ell*(x-m-k)*f(56)
        out += Q(1, 2)*m*b(31)*j
        out += Q(1, 4)*ell*(g-r-n)*k
        out += Q(1, 8)*ell*ell*(Q(16, 25)*b(57)-Q(64, 625)*z[0])
        out += Q(5, 4)*(f(34)*(h*(g-r-2*m)+mu*m+(v+n)*(m-T))
                        -j*b(31)*(h+v+n)+f(71)*h*(r-T))
    return out


def bound(z, cut=Q(0), band=None):
    """Return a lower bound on sheet minus target per H, from integer counts."""
    h, x, g, _, v = z[:5]
    if band is None:
        band = next((pair for pair in BANDS if pair[0]*h <= g <= pair[1]*h), None)
    if not (h > 0 and band and 0 <= band[0]*h <= g <= band[1]*h <= Q(9, 10)*h
            and 0 <= cut*h <= v <= TENTH*h and 1000*(x+v) <= 271*h):
        raise ValueError('outside the stated cubic domain')
    q, flip = point(z, cut)
    assert min(q) >= 0
    return (pure(q, cut, band)+linear(q, z, cut, band, flip))/h**3


def slacks(z):
    h, x, g, r, v = z[:5]
    for off in (0, 286):
        def f(i):
            return z[off+i]
        n, u, S, j, I = f(29), f(61), r-g-v+f(27), f(52), f(42)
        yield from (f(120)-h+g+2*r+v-S, f(121)-h+g+r+v-S, f(123)-h+g+r,
                    f(65)-g+r+2*n+f(31), f(75)-n, f(76)-n+S+f(31),
                    f(86)-v-n, f(80)-r+S+f(31))
        for eq in (f(34)-f(70), f(71)-f(72), f(34)+f(71)-j,
                   f(124)-x+n+j, f(125)-j, f(126)-u-j+I, f(127)-I+j,
                   f(128)-I+u, f(129)-n+I, f(178)-I+j, f(179)-u-j+I):
            yield eq
            yield -eq


def verify():
    edges = fourth_run_profile.graph()
    rows = [tuple(slacks(z)) for _, _, z in edges]
    for k, costs in enumerate(zip(*rows, strict=True)):
        p = [0]*784
        labels = [(i, j, c) for (i, j, _), c in zip(edges, costs)]
        for _ in p:
            old = p.copy()
            for i, j, c in labels:
                if p[j] > p[i]+c:
                    p[j] = p[i]+c
            if old == p:
                break
        assert all(p[j] <= p[i]+c for i, j, c in labels), k
    print(len(rows[0]), 'inequalities,', len(rows[0])*len(edges), 'arc checks')


if __name__ == '__main__':
    verify()
