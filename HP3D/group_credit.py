"""Doubled triple credit with two extra spacing costs. See GROUP_CREDIT.md."""

from fold import score
import guarded
import octahedral
from overlap import passes
import positive_triples as previous
import retained
import shells

DEDUCTION = 1424+25*127+118*200


def counts(word):
    groups, _, ell = retained.groups(word)
    return (word.count('H'), sum(n for _, n in groups), len(groups), ell,
            sum(6 <= z <= 22 for z, _ in groups[1:]),
            sum(23 <= z <= 35 for z, _ in groups[1:]),
            sum(max(0, n-2) for _, n in groups),
            sum(z in (2, 3) for z, _ in groups[1:]))


def lower(word):
    h, g, r, _, a, b, t, c = counts(word)
    if h < 273:
        return 0
    raw = 712*h-64*g-112*r-640*a-90*b+12*t-500*c-DEDUCTION
    return max(previous.lower(word), (raw+199)//200)


def sufficient(word):
    return word.count('H') >= 273 and 4*lower(word) >= 3*octahedral.upper(word)


def test(h, g, r, ell, a, b, t, c):
    margin = 225*ell+r+22*g+24*t-76*h-1280*a-180*b-1000*c
    signed = max(0, 159*ell-171*r-12*g)
    return h > 0 and 100*(12971*margin+75*signed) >= 12971*h


def new_class(word):
    return test(*counts(word))


def covered(word):
    return new_class(word) or previous.covered(word)


def fast(word):
    trial = None
    if word.count('H') >= 273 and (new_class(word) or sufficient(word)):
        trial = retained.direct(word)
        if passes(word, score(word, trial), (3, 4)):
            return trial
    path = previous.fast(word)
    if trial is not None and score(word, trial) > score(word, path):
        return trial
    return path


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
