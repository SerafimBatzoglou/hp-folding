"""Credit at every positive group with at least two flags. See GROUP_PAIRS.md."""
import crossing
from fold import score
import group_ends as old
from group_ends import RATIO, passes, upper
from halo import allowance
from run_stacks import counts
import shells

LOSS = 301625


def price(word):
    h, g, r, _, _, ones = counts(word)
    return 720*h-75*g-600*r+550*sum(u >= 2 for u in ones)


def new_class(word):
    h, g, r, ell, _, ones = counts(word)
    n = sum(u >= 2 for u in ones)
    margin = 225*ell-975*r+1100*n+75*allowance(g, r, ell)
    return h > 0 and 1000*margin >= 60001*h


def covered(word):
    return new_class(word) or old.covered(word)


def fast(word):
    if word.count('H') >= 473 and new_class(word) and not old.new_class(word):
        trial = crossing.guarded_strip(word)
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
