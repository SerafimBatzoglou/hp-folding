"""Coefficient construction of the extra MIXED_FORMS inequalities."""
from fractions import Fraction as F
from functools import cache

import owner_price
from shortcut_ratio import Form
import slot_price
import streak_profile

RAW = (*range(423, 519), *range(532, 556), *range(566, 582))
BASIS = [Form(F(i == j) for i in range(23)) for j in range(23)]


@cache
def fixed():
    from streak_returns import LINES
    e, x, mu, r, v, p = BASIS[:6]
    q, delta, lam, t, w, y, f = BASIS[16:]
    g = mu-v
    table = [q-(a*e-b*(g+r)-187500*r+c*f)/10**6 for a, b, c in LINES]
    z = (e, g, r, x, v, 2*p, delta, 2*lam, t, w, y, f)
    for row in streak_profile.forms():
        table.append(sum((a*b for a, b in zip(row, z, strict=True)), 0*e))
    assert len(table) == 18
    return tuple(Form(tuple(row)+(0,)) for row in table)


def append(table, box, raw):
    assert len(table) == 839
    table.extend(fixed())
    if raw:
        assert len(raw) == len(RAW) == 136
        table.extend(Form(tuple(row)+(0,)*5+(-1,)) for row in raw)
        bonuses = owner_price.additions(box, BASIS)
        for slot in slot_price.affine(box, BASIS):
            table.extend(Form(tuple(-slot-extra)+(1,)) for extra in bonuses)
        assert len(table) == 1041
