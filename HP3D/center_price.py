"""Joint payment from both ordered matchings. See CENTER_PRICE.md."""
from fractions import Fraction as F


def centers(x, mu, r, v, p, delta, lam, y):
    """Return the limiting lower bounds on B, free centers, and their product."""
    f, eps = x-p, F(delta, 2)
    n = min(v, r)
    assert 0 <= lam <= n and eps >= 0
    radius = min(lam, n-lam)
    t = mu
    b = 1-t
    m = max(delta, delta+2*lam-v)
    c = v+p+t*(v+2*f)
    common = F(3, 2)*(c*(p+2*lam)-t*p*lam+b*(2*p-x)*(f+m))
    common += (v+t*(v+p))*(f-lam)+b*(f*f-2*f*lam)
    common += (F(1, 2)+2*t)*eps**2-abs(5-F(21, 2)*t)*eps*radius
    common += (1-4*t)*lam**2-max(0, 1-4*t)*radius**2
    clear = max(0, 1-mu-2*r+y+m)
    return common, clear, max(0, common)*clear**2


def affine(box, basis):
    """Two affine lower bounds, with the box in x,mu,r,v,p order."""
    (xl, xh), (t, mh), (_, rh), (vl, vh), (pl, ph) = box
    e, x, _, _, v, p, *_, delta, lam, _, _, y, _ = basis
    k = max(0, 1-mh-2*rh)
    if not k:
        return 0*e, 0*e
    n = min(vh, rh)
    d = min(n, 2*(xh-pl)/3)
    low, high = max(0, xl-ph), xh-pl
    a, b = 1-2*t, 1-mh
    c = (1+t)*vl+2*t*xl+a*(pl if a >= 0 else ph)
    extra = b*low*(2*p-x) if 2*pl >= xh else 0*e
    price = F(3, 2)*(c*(p+2*lam)-t*ph*lam+extra)
    price += (vl+t*(vl+pl))*(x-p-lam)+b*(low**2*e-2*high*lam)
    price += min(0, b-3*t)*n*lam
    loss = F(3, 2)*a-t+b-(3*b if 2*pl >= xh else 0)
    price -= (max(0, loss)*d+abs(3*a-F(5, 2)*t+2*b)*n)*delta/4
    pair = max(0, pl-d/2)
    common = vl+pair+t*(vl+max(0, low-d/2))
    floor = F(3, 2)*common*pl
    stronger = floor+F(3, 4)*common*vl
    plain = k*k*price+2*k*floor*y
    return plain+2*k*floor*delta, plain+2*k*stronger*(delta+2*lam-v)
