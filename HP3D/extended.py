"""Combine the 175-row strip with the two-row sheet. See EXTENDED.md."""
from fractions import Fraction

import crossing
from fold import score
import gap_balance
from gap_balance import RATIO, allowance, counts, passes, upper
import pivot
import shells
import skip_strip


def rates(h, g, r, z, t):
    """Estimates in units of 400, up to sublinear losses."""
    d = 2*t+2*r-g+z
    return (2*(710*h-74*g-82*r), 2*(714*h-72*g-112*r+75*z+10*t),
            2*(734*h-113*g-122*r), Fraction(11025*h-11775*d, 8)+400*g)


def premium(word):
    h, g, r, ell, z, t = counts(word)
    gain = max(rates(h, g, r, z, t))+150*g+225*(ell+r)+75*allowance(g, r, ell)
    return 1000*gain >= 1500001*h


def covered(word):
    return premium(word) or gap_balance.covered(word)


def lower(word):
    """The new finite strip estimate alone, in contacts."""
    h, g, r, _, _, _ = counts(word)
    if h < 473:
        return 0
    return max(0, (734*h-113*g-122*r-303770+199)//200)


def direct(word):
    if word.count('H') < 473:
        raise ValueError('Need at least 473 H sites')
    return max((skip_strip.direct(word), crossing.guarded_strip(word), pivot.shared(word)),
               key=lambda p: score(word, p))


def fast(word):
    path = gap_balance.fast(word)
    if word.count('H') >= 473 and not passes(word, score(word, path), (3, 4)) and premium(word):
        return max((path, direct(word)), key=lambda p: score(word, p))
    return path


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
