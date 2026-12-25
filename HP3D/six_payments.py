"""A cubic lower bound retaining the counters for unmatched runs through length six."""
from fractions import Fraction as F

import four_prices as fp
import joint_clearance as joint
import middle_gap as mg
import paired_cubic as base
from slot_cubic import potentials

if not __debug__:
    raise RuntimeError('Enable assertions')

MORE = (31, 187, 199, 203)


def local(z, i):
    """Use both signs for identities. All costs are linear on graph arcs."""
    h, x, g, r, v = z[:5]
    n, u, j, I, d, S = base.observed(z, i)
    def f(k):
        return z[i+k]
    def shift(k):
        return z[(92 if i else 0)+k]
    a, b, c = f(187), f(199), f(203)
    for diff in (f(36)-d+a, f(186)-f(36), f(44)-a+b, f(198)-f(44),
                 f(200)-b, f(202)-b+c, f(201)-f(73)+a+b, f(87)-n+I,
                 shift(596)-h+x, shift(597)-h+x+n):
        yield diff
        yield -diff
    yield f(73)-a-b-c
    yield f(43)-x
    yield f(57)-x
    yield f(57)-f(27)+f(31)
    yield f(89)-h+g+v+3*(r-S)
    loss = u+j-I
    for t, (src, nxt) in enumerate(((j, d), (d, a), (a, b))):
        k = 598+6*t
        yield shift(k+1)-nxt
        yield nxt-shift(k+1)
        yield src-nxt-shift(k)
        loss -= src-nxt-shift(k)
        yield shift(k+4)-h+x
        yield h-x-shift(k+4)
        yield shift(k+5)-h+2*x+n
        if t:
            yield shift(600)-shift(k+2)
    yield loss


def point(z, band):
    q = list(mg.point(z, band))
    for i in (0, 1):
        a, b, c = (z[k+286*i] for k in MORE[1:])
        q[8+7*i] -= a
        q[9+7*i] -= a+b+c
    for k, j in ((187, 199), (199, 203), (203, None)):
        q.extend(z[k+i]-(z[j+i] if j else 0) for i in (0, 286))
    return tuple(q)


def counts(q, i):
    c4, c5, c6 = q[20+i:26:2]
    return c4+c5+c6, c5+c6, c6


def collapse(q):
    reduced = list(q[:20])
    for i in (0, 1):
        a, b, c = counts(q, i)
        reduced[8+7*i] += a
        reduced[9+7*i] += a+b+c
    return tuple(reduced)


def feature(q, cut=0):
    extra = tuple(x for pair in zip(counts(q, 0), counts(q, 1), strict=True) for x in pair)
    return (*mg.ss.feature(collapse(q), cut), *extra)


def forms(q, band, cut=0, cap=joint.CAP):
    old = mg.forms(collapse(q), band, cut, cap)
    return (*old[:44], *q, old[-1])


def pure(q, band):
    small = collapse(q)
    val = mg.pure(small, band)
    h, x, g, r, v, left, right = base.state(fp.convert(small), F(0))
    B = h-g-v
    low, high = band
    short = low < F(41, 200)
    t = F(1, 8) if short else F(1, 5)
    a = F(1, 10) if short else F(3, 20)
    b = max(F(13, 100), low-F(7, 50))
    for i, (side, opp) in enumerate(((left, right), (right, left))):
        p, n, u, j, I, d, S = side
        pp, m, w, k, J, e, T = opp
        c, C = q[18+i], q[19-i]
        N4 = counts(q, i)[0]
        val += F(5, 4)*(d-N4)*(B-r+S)*k
        def inner(p0, n0):
            return 2*t*p0-t*t*h+(t-F(271, 4000))*n0
        val += F(1, 2)*m*(C*inner(p, n)+c*inner(pp, m))
        Z = g-m-C
        price = b*(2*Z+m+v-r+T)-b*b*h
        price -= F(1, 4)*(F(271, 1000)*(m+v)+min(high, F(1, 2))*(r-T))
        val += F(3, 8)*(p-j)*(C*(2*a*p-a*a*h)+n*price)
    return val


def auxiliary(q, z, band):
    small = collapse(q)
    theta = max(F(3, 25), band[0]-F(9, 100))
    val = fp.auxiliary(small, z, band, 0, starts=False, slots=False, center=theta)
    h, x, g, r, v, left, right = base.state(fp.convert(small), F(0))
    mu, B = g+v, h-g-v
    t = F(7, 50) if band[0] < F(41, 200) else F(1, 4)
    for i, (side, opp) in enumerate(((left, right), (right, left))):
        a, b = 286*i, 286*(1-i)
        def f(k):
            return z[a+k]
        def o(k):
            return z[b+k]
        p, n, u, j, I, d, S = side
        pp, m, w, k, J, e, T = opp
        val += joint.main_slots(small, z, a, band)
        N4, N5, N6 = counts(q, i)
        # Reassign the exact-three payment to the pure cubic and use 69 itself.
        val -= F(5, 4)*(f(36)*(B-r+S)*k+h*f(44)*(pp-k-e))
        L = B-r+S
        for src, idx in ((d-N4, 194), (N4, 195), (N5-N6, 210), (N6, 211)):
            val += F(5, 4)*src*(h*o(idx)+L*o(idx+2))
        val += F(5, 4)*((N4-N5)*(h*o(69)+mu*o(206))
                        +N5*(h*(o(205)+o(208))+mu*o(207))
                        +h*(p-j-d-N4-N5)*o(209)+(n-I)*(B-3*(r-S))*o(88))
        tail = (3-t*t)*h+(2*t-F(9, 2))*x-F(1, 2)*(n+m)
        for l, (src, follow) in enumerate(((I-u-d, d), (d-N4, N4), (N4-N5, N5))):
            idx = 600+92*(1-i)+6*l
            val += tail*(src*z[idx]+follow*z[idx+1])
    return val


if __name__ == '__main__':
    edges = base.fourth_run_profile.graph()
    for i in (0, 286):
        for j, weights in enumerate(zip(*(local(z, i) for _, _, z in edges), strict=True)):
            assert potentials([(a, b, v) for (a, b, _), v in zip(edges, weights, strict=True)]), (i, j)
        print(j+1, 'checks on', len(edges), 'arcs in scan', i)
