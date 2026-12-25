"""Competing guaranteed payments in the guarded sheet. See SPLIT_GUARD.md."""
from fractions import Fraction as F

from forced_ratio import BASIS, directional

COMMON = (*range(423, 519), *range(532, 556), *range(566, 582))
COPIED = (*range(532, 556), *range(566, 582))


def adjust(table, box, active):
    """Change GUARDED (6) to the unconditional form, return conditional copies."""
    if not active:
        return [table[170]]*len(COPIED)
    e, _, _, _, v, _, _, _, V, *_, delta = BASIS
    (xl, xh), (ml, mh), (_, rh), (vl, vh), (pl, ph) = box
    assert mh > 0
    k = max(0, 1-mh-2*rh)
    a, d, _, pairs, _ = directional(box, True)
    n = min(vh, rh)
    safe = max(0, ml-xh-2*vh-rh, d-n)
    c = vl+pairs+ml*(d+vl)
    b = F(3, 2)*c*pl+max(0, xl-ph-n)*((1-mh)*safe+ml*(pairs+vl)+vl)
    plus = b+F(3, 4)*c*vl
    j = delta+2*V/mh-v
    first = 4*k*b*delta
    second = 4*k*plus*j
    if 10*pl > 7*xh:
        cap = min(vh, rh, 2*(xh-pl)/3)
        raw = ml-rh-vh-ph-cap/2-ml*(a+vh)
        multiple = F(3, 2)*k*k*(2*pl-xh)
        second += multiple*(j+min(0, raw)*e)
        if raw >= 0:
            first += multiple*delta
    else:
        # The old payment already uses the conditional bound here.
        first += F(3, 2)*k*k*(1-ml)*pl*(delta-j)-second
        second = 0*e
    alternatives = [table[i]-second for i in COPIED]
    for i in COMMON:
        table[i] -= first
    return alternatives
