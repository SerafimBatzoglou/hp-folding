"""Grouped prefix inequalities for arbitrary H subsequences. See GROUP_STRIP.md."""

import octahedral
import shells
import skip_strip
import template_strip
from fold import score
from overlap import passes
from retained import direct
from shelf import stats

RATIO = (7417, 10000)
RATES = ((726, 300, 140), (739, 350, 109))
ERROR = (1452, 1478)


def credit(rate, h, g, r):
    a, b, c = rate
    return a*h-(b-200)*g-c*r


def lower(word):
    """Certified contacts of retained.direct for h >= 273."""
    h, g, r, _ = stats(word)
    if h < 273:
        return 0
    return max((credit(rate, h, g, r)-err-25*124-200*118+199)//200
               for rate, err in zip(RATES, ERROR, strict=True))


def sufficient(word):
    """True certifies three quarters for retained.direct at the given size."""
    return word.count("H") >= 273 and 4*lower(word) >= 3*octahedral.upper(word)


def new_class(word):
    """Compare five strip rates with the signed upper bound at k=16."""
    h, g, r, ell = stats(word)
    if h == 0:
        return False
    best = max(credit(rate, h, g, r) for rate in (*skip_strip.RATES, *RATES))
    upper = 4355*(20*h-2*g-3*(r+ell))-(87*ell-99*r-12*g)
    return 1000*(8710*best-75*upper) >= 8710*h


def covered(word):
    return new_class(word) or template_strip.covered(word)


def fast(word):
    """No bounded-H exact search."""
    path = template_strip.fast(word)
    if sufficient(word) and not passes(word, score(word, path), (3, 4)):
        return direct(word)
    return path


def solve(word):
    """All-length polynomial-time theorem, with a potentially costly exact fallback."""
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, RATIO):
        return path
    return shells.exact(word)
