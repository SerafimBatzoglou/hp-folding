"""A stronger upper bound by counting intervals that end at the same corner."""
from fractions import Fraction

from fold import score
import joint_bonus
from shelf import stats
import shells
from uniform_gain import RATIO, fast


def allowance(g, r, long):
    """Homogeneous lower bound on the loss D. Use both colors."""
    lo, hi = sorted((long, r))
    loss = Fraction(0)
    for k in range(4, 33):
        num = (6*k-9)*hi-(6*k+3)*lo-12*g
        if k <= 8:
            den = 12*k*k+16*k-91
        else:
            num *= 3
            den = 36*k*k+50*k-289
        loss = max(loss, Fraction(num, den))
    return loss


def upper(word):
    h, g, r, long = stats(word)
    if h <= 1:
        return 0
    loss = max(18, allowance(g, r, long))
    return (20*h+4-2*g-3*(r+long)-loss)//4


def premium(word):
    h, g, r, long, z, t = joint_bonus.counts(word)
    base = 6*g+r+225*long+150*z+20*t
    return 1000*(base+75*allowance(g, r, long)) >= 72001*h


def covered(word):
    return premium(word) or joint_bonus.covered(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    cap = upper(word)

    def passes(ratio):
        a, b = ratio
        return b*value >= a*cap or shells.passes(word, value, ratio)

    if passes((3, 4)) or (not covered(word) and passes(RATIO)):
        return path
    return shells.exact(word)
