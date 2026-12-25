"""Count groups of four or more positive gaps. See FOURTH_GROUP.md."""
import availability_gain as old
from availability_gain import RATIO, block, passes, upper
import bridge_credit
from fold import score
from graded_groups import LOSS
from halo import allowance
from run_stacks import counts
import shells


def price(data):
    h, g, r, _, _, ones = data
    long_groups = sum(u >= 4 for u in ones)
    packs = sum(max(0, (u-33)//6) for u in ones)
    return 720*h-45*g-238*r-167*long_groups+350*packs


def new_class(word):
    data = counts(word)
    h, g, r, ell = data[:4]
    target = 20*h-2*g-3*(r+ell)-allowance(g, r, ell)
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
