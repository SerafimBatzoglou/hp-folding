"""FCC strip guarantee from four counts with unrestricted HH spacings."""

from fold import score
import group_credit as previous
import guarded
import octahedral
from overlap import passes
import retained
import shells

ERROR = 1408
DEDUCTION = ERROR+25*127+200*118


def counts(word):
    groups, _, ell = retained.groups(word)
    return (word.count('H'), sum(n for _, n in groups), len(groups), ell,
            sum(n >= 2 for _, n in groups))


def lower(word):
    h, g, r, _, u = counts(word)
    if h < 273:
        return 0
    raw = 704*h-31*g-148*r-140*u-DEDUCTION
    return max(previous.lower(word), (raw+199)//200)


def sufficient(word):
    return word.count('H') >= 273 and 4*lower(word) >= 3*octahedral.upper(word)


def test(h, g, r, ell, u):
    margin = 225*ell+88*g-71*r-280*u-92*h
    signed = max(0, 159*ell-171*r-12*g)
    return h > 0 and 100*(12971*margin+75*signed) >= 12971*h


def new_class(word):
    return test(*counts(word))


def covered(word):
    return new_class(word) or previous.covered(word)


def fast(word):
    if word.count('H') >= 273 and (new_class(word) or sufficient(word)):
        trial = retained.direct(word)
        if passes(word, score(word, trial), (3, 4)):
            return trial
        return max((trial, previous.fast(word)), key=lambda path: score(word, path))
    return previous.fast(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
