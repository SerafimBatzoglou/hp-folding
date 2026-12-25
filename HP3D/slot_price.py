"""Five-row payments at an arbitrary core and on a box. See SLOT_PRICE.md."""
from fractions import Fraction as F

import center_price


def point(x, mu, r, v, p, delta, lam, t, y):
    """Estimate side repair contacts per H with no word regularity hypothesis."""
    f = x-p
    n = min(v, r)
    radius = min(lam, n-lam)
    gap = F(delta, 2)+radius
    low, high = max(0, f-lam-gap), f-lam+gap
    b = 1-mu
    m = max(delta, delta+2*lam-v)
    singles = max(0, mu-2*v-x-r, t-x)
    interior = max(0, b*(t-x), t-x-mu*high)
    base, k, _ = center_price.centers(x, mu, r, v, p, delta, lam, y)
    e = max(0, b-r+m)
    d = max(0, r-max(y, m)-v+lam-radius)
    pair = max(0, p-F(delta, 2))
    common = v+pair+mu*(v+max(0, f-F(delta, 2))+low)
    single = v+mu*(v+pair)+max(b*low, singles-mu*high)
    first = min(F(3, 2)*common, single)
    full = max(0, base+F(3, 2)*p*interior+(f-lam)*max(0, singles-high))
    return k*(k+d)*full+(e-k)*(e+k+d)*f*first


def affine(box, basis):
    """Twelve affine additions to the raw active CASCADE rows."""
    (xl, xh), (ml, mh), (_, rh), (vl, vh), (pl, ph) = box
    one, x, _, r, v, p, *_, delta, lam, t, _, y, _ = basis
    k = 1-mh-2*rh
    if k <= 0:
        return (0*one,)*12
    e = 1-mh-rh
    n = min(rh, vh)
    dh = min(n, 2*(xh-pl)/3)
    low, high = max(0, xl-ph), xh-pl
    lower = max(0, low-dh/2)
    wmin, wmax = max(0, lower-n), high+dh/2
    pairs = max(0, pl-dh/2)
    singles = max(0, ml-2*vh-xh-rh)
    common = F(3, 2)*(vl+pairs+ml*(vl+lower+wmin))
    short = vl+ml*(vl+pairs)+max((1-mh)*wmin, singles-mh*wmax)
    minimum = min(common, short)
    floor = common*pl+low*min(2*common, short)
    extra = (r-y)*((k+e)*low*minimum)
    extra += k*k*max(0, singles-wmax)*(x-p-lam)
    return tuple(z+extra+k*floor*space+F(3, 2)*k*k*pl*inside
                 for z in center_price.affine(box, basis)
                 for space in (0*one, r-y-2*v)
                 for inside in (0*one, (1-mh)*(t-x), t-x-mh*wmax*one))
