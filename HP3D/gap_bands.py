"""Pricing the two ranges of exceptional HH spacings. See GAP_BANDS.md."""

from fold import score
import guarded
import octahedral
from overlap import passes
import retained
import shells
import split_spacing


def counts(word):
    groups, _, ell = retained.groups(word)
    return (word.count('H'), sum(n for _, n in groups), len(groups), ell,
            sum(6 <= z <= 22 for z, _ in groups[1:]),
            sum(23 <= z <= 35 for z, _ in groups[1:]))


def lower(word):
    """Best of the two simultaneous strip inequalities, including Stage 136."""
    h, g, r, _, a, b = counts(word)
    if h < 273:
        return 0
    base = 717*h-75*g-112*r-640*(a+b)-28134
    other = 712*h-64*g-112*r-640*a-90*b-28199
    return max(0, (max(base, other)+199)//200)


def sufficient(word):
    return word.count('H') >= 273 and 4*lower(word) >= 3*octahedral.upper(word)


def test(h, g, r, ell, a, b):
    slack = 225*ell+r+22*g-76*h-1280*a-180*b
    signed = max(0, 159*ell-171*r-12*g)
    return h > 0 and 100*(12971*slack+75*signed) >= 12971*h


def new_class(word):
    return test(*counts(word))


def covered(word):
    return new_class(word) or split_spacing.covered(word)


def fast(word):
    trial = None
    if word.count('H') >= 273 and (new_class(word) or sufficient(word)):
        trial = retained.direct(word)
        if passes(word, score(word, trial), (3, 4)):
            return trial
    path = split_spacing.fast(word)
    if trial is not None and score(word, trial) > score(word, path):
        return trial
    return path


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
