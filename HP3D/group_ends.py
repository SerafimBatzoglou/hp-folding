"""Strip bonus for positive groups of size at least three. See GROUP_ENDS.md."""
import crossing
from fold import score
import halo
from halo import RATIO, passes, upper
from run_stacks import counts
import shells

LOSS = 301065


def price(word):
    h, g, r, ell, _, ones = counts(word)
    k = sum(u >= 3 for u in ones)
    return 720*h-75*g-300*r+270*k


def new_class(word):
    h, g, r, ell, _, ones = counts(word)
    k = sum(u >= 3 for u in ones)
    margin = 225*ell-375*r+540*k+75*halo.allowance(g, r, ell)
    return h > 0 and 1000*margin >= 60001*h


def covered(word):
    return new_class(word) or halo.covered(word)


def fast(word):
    if word.count('H') >= 473 and new_class(word):
        trial = crossing.guarded_strip(word)
        if passes(word, score(word, trial), (3, 4)):
            return trial
        return max((trial, halo.fast(word)), key=lambda p: score(word, p))
    return halo.fast(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
