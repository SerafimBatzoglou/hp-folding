"""A strip price charging once per positive group of at least two gaps."""

from itertools import groupby

import borrow_slab
from borrow_slab import RATIO, passes, upper
import crossing
from fold import score, split
from ridge_slots import allowance
from shelf import stats
import shells

LOSS = 305660


def groups(word):
    flags = (v > 0 for v in split(word)[1])
    return sum(1 for pos, it in groupby(flags) if pos and sum(it) >= 2)


def new_class(word):
    h, g, r, ell = stats(word)
    credit = 70*g-155*r-3060*groups(word)+225*ell+75*allowance(g, r, ell)
    return h > 0 and 500*credit >= 8001*h


def lower(word):
    h, g, r, _ = stats(word)
    return (max(0, (742*h-40*g-190*r-1530*groups(word)-LOSS+199)//200)
            if h >= 473 else 0)


def covered(word):
    return new_class(word) or borrow_slab.covered(word)


def fast(word):
    if word.count('H') < 473 or not new_class(word):
        return borrow_slab.fast(word)
    path = crossing.guarded_strip(word)
    if passes(word, score(word, path), (3, 4)):
        return path
    return max((path, borrow_slab.fast(word)), key=lambda w: score(word, w))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
