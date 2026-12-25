"""Residual release or side payment. Add to SLOT_PRICE affine only."""
from fractions import Fraction as F


def rates(box):
    (xl, xh), (_, mh), (rl, rh), (vl, vh), (pl, ph) = box
    n = min(vh, rh)
    dh = min(n, F(2, 3)*(xh-pl))
    a = min(F(1, 2), xh, xh-pl+dh/2)
    d = max(0, xl-ph-dh/2, xl-2*ph, F(2, 3)*(xl-ph))
    c = 7-(3+3*mh)*a
    b = 1-mh
    h = max(0, b-2*rh)**2
    price = min(h*(xl+F(1, 2)*max(0, pl-dh/2)), (c-2*h)*d)
    return n, dh, a, d, c, b, h, price


def additions(box, basis):
    """Four independent affine bounds for the extra gain."""
    (xl, xh), (_, _), (rl, _), (vl, vh), (pl, ph) = box
    one, x, _, _, v, p, *_, lam, _, _, _, _ = basis
    n, dh, a, d, c, b, h, price = rates(box)
    f = x-p
    above = c*d-price-2*h*d
    late = 2*pl-dh-xh
    after = max(0, d-n)*(d+max(rl, vl)+(b if late >= 0 else 0))
    extra = h*(max(0, rl-vh)*d*(f+2*lam)
               +b*max(0, late)*(f-lam)+after*lam)
    plain = b*price*lam+extra
    tangent = 2*b*h*n*(lam-n*one/4)
    excess = b*(above*(2*lam-v)+(2+a)*n*(2*lam-n*one))
    return plain, plain+tangent, plain+excess, plain+tangent+excess
