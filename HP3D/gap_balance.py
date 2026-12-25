"""Combine four strip estimates with the loss at ridge ends. See GAP_BALANCE."""
import crossing
from fold import score
from joint_bonus import counts
import retained
import ridge_slots
from ridge_slots import RATIO, allowance, upper
import shells
import skip_strip


def rates(h, g, r, z, t):
    """Each term is a lower estimate in units of 200, before fixed losses."""
    return (710*h-74*g-82*r, 714*h-72*g-112*r+75*z+10*t,
            739*h-150*g-109*r, 741*h-65*g-200*r-250*t)


def premium(word):
    h, g, r, long, z, t = counts(word)
    gain = 2*max(rates(h, g, r, z, t))+150*g+225*(long+r)+75*allowance(g, r, long)
    return 1000*gain >= 1500001*h


def covered(word):
    return premium(word) or ridge_slots.covered(word)


def lower(word):
    h, g, r, _, z, t = counts(word)
    if h < 473:
        return 0
    a, b, c, d = rates(h, g, r, z, t)
    return max(0, (3*a-57118+599)//600, (b-316435+199)//200,
               (c-28178+199)//200, (d-28257+199)//200)


def direct(word):
    """Three physical walks for the four rates. Needs at least 473 H's."""
    if word.count('H') < 473:
        raise ValueError('Need at least 473 H sites')
    return max((skip_strip.direct(word), crossing.guarded_strip(word), retained.direct(word)),
               key=lambda path: score(word, path))


def passes(word, value, ratio):
    a, b = ratio
    return b*value >= a*upper(word) or shells.passes(word, value, ratio)


def fast(word):
    path = ridge_slots.fast(word)
    if word.count('H') >= 473 and not passes(word, score(word, path), (3, 4)) and premium(word):
        return max((path, direct(word)), key=lambda p: score(word, p))
    return path


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
