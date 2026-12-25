"""Use just the length-two shift in a twenty-coordinate proof."""
from fractions import Fraction as F
from pathlib import Path

import four_prices as fp
import joint_clearance as jc
import middle_gap as mg
import paired_cubic as base
import six_payments as six

if not __debug__:
    raise RuntimeError('Enable assertions')

FILE = Path(__file__).with_name('short_shift_weights.txt')
BANDS = ((F(187, 1000), F(19, 100)), (F(325, 1000), F(335, 1000)))


def parent(band):
    lo, hi = band
    return next(b for b in jc.BANDS if b[0] <= lo < hi <= b[1])


def pure(q, band):
    # With the last six coordinates zero, remove the exact-three payment.
    # Use its flow version below so it applies even to runs longer than three.
    val = six.pure((*q, 0, 0, 0, 0, 0, 0), parent(band))
    h, x, g, r, v, a, b = base.state(fp.convert(q), mg.CUT)
    for left, right in ((a, b), (b, a)):
        val -= F(5, 4)*left[5]*(h-g-v-r+left[6])*right[3]
    return val


def auxiliary(q, z, band):
    whole = parent(band)
    theta = max(F(3, 25), whole[0]-F(9, 100))
    out = fp.auxiliary(q, z, whole, mg.CUT, starts=False, slots=False, center=theta)
    h, x, g, r, v, a, b = base.state(fp.convert(q), mg.CUT)
    t = F(7, 50) if whole[0] < F(41, 200) else F(1, 4)
    for i, (left, right) in enumerate(((a, b), (b, a))):
        out += jc.main_slots(q, z, i*286, whole)
        p, n, u, j, I, d, S = left
        m = right[1]
        out += F(5, 4)*(n-I)*(h-g-v-3*(r-S))*z[88+286*(1-i)]
        price = (3-t*t)*h+(2*t-F(9, 2))*x-F(1, 2)*(n+m)
        k = 600+92*(1-i)
        out += price*((I-u-d)*z[k]+d*z[k+1])
    return out


def verify(tables):
    for band, table in tables.items():
        base.verify(band, table, pure=pure, feature=mg.ss.feature, forms=mg.forms,
                    cut=mg.CUT, cap=mg.CAP, more=mg.ss.MORE)
    base.graph(tables, auxiliary=auxiliary, cut=mg.CUT, cap=mg.CAP, more=mg.ss.MORE)


if __name__ == '__main__':
    verify(mg.read(FILE, BANDS))
