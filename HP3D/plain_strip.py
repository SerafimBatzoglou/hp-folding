"""Cancel the positive gap count in the three-quarter comparison."""

import crossing
from fold import score
from pivot import pivot
from ridge_slots import allowance, upper
from shelf import stats
import shells
import span_rail
from span_rail import RATIO

LOSS = 300525


def passes(word, value, ratio):
    a, b = ratio
    return b*value >= a*upper(word) or shells.passes(word, value, ratio)


def new_class(word):
    """All lengths, including with either terminal tail."""
    h, g, r, ell = stats(word)
    extra = max(0, 70*g+140*r-60*h)
    return h > 0 and 1000*(225*ell+r+75*allowance(g, r, ell)+extra) >= 60001*h


def lower(word):
    """Guaranteed score of direct, before the bounded-H correction."""
    h, g, r, _ = stats(word)
    if h < 473:
        return 0
    return max(0, (720*h-75*g-112*r-LOSS+199)//200,
               (2070*h-120*g-126*r-56758+599)//600)


def direct(word):
    if word.count('H') < 473:
        raise ValueError('Use at least 473 H residues')
    return max((pivot(word), crossing.guarded_strip(word)), key=lambda w: score(word, w))


def covered(word):
    return new_class(word) or span_rail.covered(word)


def fast(word):
    if word.count('H') >= 473 and new_class(word):
        path = direct(word)
        if passes(word, score(word, path), (3, 4)):
            return path
        return max((path, span_rail.fast(word)), key=lambda w: score(word, w))
    return span_rail.fast(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
