"""Triple-positive credits for the retained strip. See POSITIVE_TRIPLES.md."""

from fold import score
import gap_bands
import guarded
import octahedral
from overlap import passes
import retained
import shells
import surface_shift

ERROR = 1424
DEDUCTION = ERROR+25*127+118*200


def counts(word):
    groups, _, ell = retained.groups(word)
    return (word.count('H'), sum(n for _, n in groups), len(groups), ell,
            sum(6 <= z <= 22 for z, _ in groups[1:]),
            sum(23 <= z <= 35 for z, _ in groups[1:]),
            sum(max(0, n-2) for _, n in groups))


def lower(word):
    h, g, r, _, a, b, t = counts(word)
    if h < 273:
        return 0
    raw = 712*h-64*g-112*r-640*a-90*b+6*t-DEDUCTION
    return max(gap_bands.lower(word), (raw+199)//200)


def sufficient(word):
    return word.count('H') >= 273 and 4*lower(word) >= 3*octahedral.upper(word)


def test(h, g, r, ell, a, b, t):
    margin = 225*ell+r+22*g+12*t-76*h-1280*a-180*b
    signed = max(0, 159*ell-171*r-12*g)
    return h > 0 and 100*(12971*margin+75*signed) >= 12971*h


def new_class(word):
    return test(*counts(word))


def covered(word):
    return new_class(word) or surface_shift.covered(word)


def fast(word):
    trial = None
    if word.count('H') >= 273 and (new_class(word) or sufficient(word)):
        trial = retained.direct(word)
        if passes(word, score(word, trial), (3, 4)):
            return trial
    path = surface_shift.fast(word)
    if trial is not None and score(word, trial) > score(word, path):
        return trial
    return path


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
