"""FCC optimum bound from neighboring tetrahedral and octahedral cells. See HALO.md."""
from fractions import Fraction

from fold import score
import run_stacks
from shelf import stats
import shells
import trim_stacks as old
from trim_stacks import RATIO


def allowance(g, r, long):
    small, large = sorted((r, long))
    loss = Fraction(0)
    for k in range(4, 33):
        num = (6*k-9)*large-(6*k+3)*small-12*g
        if k <= 8:
            loss = max(loss, Fraction(4*num, 48*k*k+39*k-408))
        else:
            loss = max(loss, Fraction(num, 12*k*k+14*k-137))
    return loss


def upper(word):
    h, g, r, long = stats(word)
    if h <= 1:
        return 0
    return (20*h+4-2*g-3*(r+long)-max(18, allowance(g, r, long)))//4


def new_class(word):
    data = run_stacks.counts(word)
    h, g, r, long = data[:4]
    bound = 20*h-2*g-3*(r+long)-allowance(g, r, long)
    return h > 0 and 10000*(4*old.lower(data)-150*bound) >= 8*h


def covered(word):
    return new_class(word) or old.covered(word)


def passes(word, value, ratio):
    a, b = ratio
    return b*value >= a*upper(word) or old.passes(word, value, ratio)


def fast(word):
    if word.count('H') >= run_stacks.MINIMUM and new_class(word) and not old.new_class(word):
        direct = run_stacks.direct(word)
        if passes(word, score(word, direct), (3, 4)):
            return direct
        return max((direct, old.fast(word)), key=lambda p: score(word, p))
    return old.fast(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
