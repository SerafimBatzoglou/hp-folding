"""Direct scalar evaluation of the extra MIXED_FORMS prices."""
from fractions import Fraction as F
from pathlib import Path

PROFILE = [list(map(int, s.split())) for s in
           Path(__file__).with_name('streak_forms.txt').read_text().splitlines()]


def price_at(i, z, box):
    x, mu, r, v, p = z[:5]
    q, delta, lam, t, w, y, streak, credit = z[15:]
    if i < 842:
        a, b, c = ((453102, 409649, 25000), (453293, 412267, 48960),
                   (453469, 414674, 70600))[i-839]
        return q+3*r/16+(b*(mu-v+r)-a-c*streak)/100000
    if i < 857:
        point = (1, mu-v, r, x, v, 2*p, delta, 2*lam, t, w, y, streak)
        return sum(k*a for k, a in zip(PROFILE[i-842], point, strict=True))

    assert 993 <= i < 1041
    slot, owner = divmod(i-993, 4)
    center, side = divmod(slot, 6)
    (l, h), (s, S), (j, J), (u, U), (o, O) = box
    b = 1-S
    k = b-2*J
    assert k > 0
    H = k*k
    n = min(U, J)
    D = min(2*(h-o)/3, n)
    low, high = max(0, l-O), h-o
    pair = max(F(0), o-D/2)
    run = max(0, low-D/2)
    wide, thin = high+D/2, max(0, run-n)
    singles = max(0, s-h-J-2*U)
    f = x-p

    # CENTER_PRICE, with the two separate tangents to the clearance.
    c0 = (1+s)*u+2*s*l+min((1-2*s)*o, (1-2*s)*O)
    linear = c0*(p+2*lam)-s*O*lam
    loss = F(3, 2)-4*s+b
    if 2*o >= h:
        linear += b*low*(2*p-x)
        loss -= 3*b
    a0 = 3*linear/2+((1+s)*u+s*o)*(f-lam)
    a0 += b*low**2+(min(0, b-3*s)*n-2*b*high)*lam
    a0 -= delta*(max(0, loss)*D+abs(6-17*s+4*b)*n/2)/4
    mass = F(3, 2)*((1+s)*u+pair+s*run)
    result = H*a0+2*k*mass*(o*y+((o+u/2)*(delta+2*lam-v) if center else o*delta))

    # SLOT_PRICE. Side selects one of two space and three interior estimates.
    long = mass+F(3, 2)*s*thin
    short = u+s*(u+pair)+max(b*thin, singles-S*wide)
    result += (2*b-3*J)*low*min(long, short)*(r-y)
    result += H*max(0, singles-wide)*(f-lam)
    if side >= 3:
        result += k*(long*o+low*min(2*long, short))*(r-y-2*v)
    inside = (0, b*(t-x), t-x-S*wide)[side % 3]
    result += F(3, 2)*H*o*inside

    # OWNER_PRICE. Both optional terms can be used independently.
    d = max(run, l-2*O, 2*(l-O)/3)
    a = min(F(1, 2), h, wide)
    rate = (7-3*(1+S)*a-2*H)*d
    L = min(H*(l+pair/2), rate)
    late = 2*o-h-D
    piece = max(0, j-U)*d*(f+2*lam)
    piece += max(0, d-n)*(d+max(j, u)+b*(late >= 0))*lam
    piece += b*max(0, late)*(f-lam)
    result += H*piece+b*L*lam
    if owner % 2:
        result += b*H*n*(2*lam-n/2)
    if owner >= 2:
        result += b*((rate-L)*(2*lam-v)+(2+a)*n*(2*lam-n))
    return credit-result
