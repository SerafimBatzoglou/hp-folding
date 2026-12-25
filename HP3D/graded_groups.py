"""Increasing prices for the end of a positive group. See GRADED_GROUPS.md."""
import bridge_credit
from fold import score
from halo import allowance
from run_stacks import counts
import shells
import shifted_bypass as old
from shifted_bypass import RATIO, block, passes, upper

LOSS = 420225


def price(data):
    h, g, r, _, _, ones = data
    packs = sum(max(0, (u-33)//6) for u in ones)
    return 720*h-45*g-405*r+125*ones.count(1)+85*ones.count(2)+350*packs


def new_class(word):
    data = counts(word)
    h, g, r, long = data[:4]
    target = 20*h-2*g-3*(r+long)-allowance(g, r, long)
    return h > 0 and 1000*(2*price(data)-75*target) >= h


def covered(word):
    return new_class(word) or old.covered(word)


def fast(word):
    if word.count('H') >= 1000 and new_class(word):
        trial = bridge_credit.direct(word)
        if passes(word, score(word, trial), (3, 4)):
            return trial
        return max((trial, old.fast(word)), key=lambda p: score(word, p))
    return old.fast(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
