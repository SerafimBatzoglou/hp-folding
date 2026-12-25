"""Recognize and certify the stronger simultaneous gap bonuses."""

from fold import score
from octahedral import upper
from overlap import passes
import shells
import triple_gain
from triple_gain import counts, fast
from uniform import RATIO


def premium(word):
    h, g, r, l, z, t = counts(word)
    return 1000*(6*g+r+225*l+150*z+20*t) >= 72001*h


def lower(word):
    """Guaranteed contacts of crossing.guarded_strip, without building it."""
    h, g, r, _, z, t = counts(word)
    if h < 473:
        return 0
    return max(0, (714*h-72*g-112*r+75*z+10*t-316435+199)//200)


def sufficient(word):
    return 4*lower(word) >= 3*upper(word)


def covered(word):
    return premium(word) or triple_gain.covered(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
