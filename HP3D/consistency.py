"""Geometric upper bound and strengthened ratio. See CONSISTENCY.md."""

from fold import score
import one_strip
from pivot import pivot as direct
import retained
from shelf import stats
import shells


def loss_floor(g, r, long):
    """Lower bound on 2*delta-6*g-3*(r+long) for nonempty H sets."""
    lo, hi = sorted((long, r))
    loss = 12
    for k in range(2, 33):
        n = (6*k-9)*hi-(6*k+3)*lo-12*g
        if k < 11:
            n *= 4
            den = 272*k+12+61*(k-1)*(k-2)
        else:
            den = 16*k*k+14*k+35
        loss = max(loss, -(-n//den))
    return loss


def upper(word):
    h, g, r, long = stats(word)
    if not h:
        return 0
    return (20*h+4-2*g-3*r-3*long-loss_floor(g, r, long))//4


def sufficient(word):
    """Sufficient for one PIVOT walk to pass the three-quarter test."""
    h, g, r, long = stats(word)
    if h < 99:
        return False
    if 16353360*long > 5341983*h+2759601061 or one_strip.sufficient(word):
        return True
    extra = 225*(loss_floor(g, r, long)-12)
    return any(675*long+b*g+c*r+extra > a*h+cost for a, b, c, cost in (
        (144, -204, -57, 112904), (240, 6, 183, 112136), (84, -450, 21, 113084),
        (276, 192, -477, 112028), (228, 18, 3, 112172)))


def covered(word):
    h, g, long, d = one_strip.counts(word)
    return (150*long >= 49*h or one_strip.covered(h, g, long, d)
            or retained.covered(word))


def passes(word, contacts, ratio):
    a, b = ratio
    return b*contacts >= a*upper(word) or shells.passes(word, contacts, ratio)


def fast(word):
    result = retained.fast(word)
    if sufficient(word) and not passes(word, score(word, result), (3, 4)):
        return max((result, direct(word)), key=lambda p: score(word, p))
    return result


def solve(word):
    """All lengths. The exact fallback can be expensive."""
    result = fast(word)
    ratio = (3, 4) if covered(word) else (7403, 10000)
    if passes(word, score(word, result), ratio):
        return result
    return shells.exact(word)
