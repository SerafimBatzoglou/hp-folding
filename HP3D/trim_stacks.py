"""Tighten both ends of a long positive group before stack insertion."""

from fold import score
import overlap_rows as old
from overlap_rows import RATIO, passes, upper, block
from ridge_slots import allowance
import run_stacks as stacks
import shells


def lower(data):
    h, g, r, _, zeros, ones = data
    packs = sum(max(0, (u-33)//6) for u in ones)
    a, b = stacks.rewards(zeros, ())
    return max(744*h-138*g-145*r+a+764*packs, 720*h-75*g-112*r+b+530*packs)


def new_class(word):
    data = stacks.counts(word)
    h, g, r, ell = data[:4]
    bound = 20*h-2*g-3*(r+ell)-allowance(g, r, ell)
    return h > 0 and 10000*(4*lower(data)-150*bound) >= 8*h


def covered(word):
    return new_class(word) or old.covered(word)


def fast(word):
    if word.count('H') >= stacks.MINIMUM and new_class(word):
        path = stacks.direct(word)
        if passes(word, score(word, path), (3, 4)):
            return path
        return max((path, old.fast(word)), key=lambda p: score(word, p))
    return old.fast(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
