"""Three quarters from a long-gap count with a local correction. See SPLIT_SPACING.md."""

import few_groups
from fold import score
import guarded
import octahedral
from overlap import passes
import retained
import shells


def counts(word):
    groups, _, ell = retained.groups(word)
    return (word.count('H'), sum(n for _, n in groups), len(groups), ell,
            sum(6 <= z <= 35 for z, _ in groups[1:]))


def lower(word):
    h, g, r, _, e = counts(word)
    if h < 273:
        return 0
    return max(0, (717*h-75*g-112*r-640*e-28134+199)//200)


def sufficient(word):
    return word.count('H') >= 273 and 4*lower(word) >= 3*octahedral.upper(word)


def test(h, g, r, ell, e):
    a = 225*ell+r-66*h-1280*e
    b = max(0, 159*ell-171*r-12*g)
    return h > 0 and 100*(12971*a+75*b) >= 12971*h


def new_class(word):
    return test(*counts(word))


def covered(word):
    return new_class(word) or few_groups.covered(word)


def fast(word):
    trial = None
    if word.count('H') >= 273 and (new_class(word) or sufficient(word)):
        trial = retained.direct(word)
        if passes(word, score(word, trial), (3, 4)):
            return trial
    path = few_groups.fast(word)
    if trial is not None and score(word, trial) > score(word, path):
        return trial
    return path


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
