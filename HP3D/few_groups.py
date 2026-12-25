"""Retained strip rate for few groups of positive gaps. See FEW_GROUPS.md."""

from fold import score
import guarded
import octahedral
from overlap import passes
import retained
import run_debit
from shelf import stats
import shells

A, B, C, END = 728, 275, 310, 1456
K = END+25*124+200*118


def lower(word):
    h, g, r, _ = stats(word)
    if h < 273:
        return 0
    return max(0, (A*h-(B-200)*g-C*r-K+199)//200)


def sufficient(word):
    return word.count('H') >= 273 and 4*lower(word) >= 3*octahedral.upper(word)


def test(h, g, r, ell):
    margin = 225*ell-(2*C-225)*r-44*h
    signed = max(0, 87*ell-99*r-12*g)
    return h > 0 and 100*(4355*margin+75*signed) >= 4355*h


def new_class(word):
    return test(*stats(word))


def covered(word):
    return new_class(word) or run_debit.covered(word)


def fast(word):
    trial = None
    if word.count('H') >= 273 and (new_class(word) or sufficient(word)):
        trial = retained.direct(word)
        if passes(word, score(word, trial), (3, 4)):
            return trial
    path = run_debit.fast(word)
    if trial is not None and score(word, trial) > score(word, path):
        return trial
    return path


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
