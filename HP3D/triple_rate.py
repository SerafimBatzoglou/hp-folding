"""FCC folding with a linear allowance for overlapping triples. See TRIPLE_RATE.md."""

from fold import score
import guarded
import octahedral
from overlap import passes
import pair_groups as previous
import retained
import shells


def counts(word):
    groups, _, ell = retained.groups(word)
    return (word.count('H'), sum(n for _, n in groups), len(groups), ell,
            sum(max(0, n-2) for _, n in groups))


def lower(word):
    h, g, r, _, t = counts(word)
    if h < 273:
        return 0
    bound = (741*h-65*g-200*r-250*t-28257+199)//200
    return max(previous.lower(word), bound)


def test(h, g, r, ell, t):
    margin = 225*ell+20*g-175*r-500*t-18*h
    return h > 0 and (2000*t <= 7*h or 100*margin >= h)


def new_class(word):
    return test(*counts(word))


def sufficient(word):
    return word.count('H') >= 273 and 4*lower(word) >= 3*octahedral.upper(word)


def covered(word):
    return new_class(word) or previous.covered(word)


def fast(word):
    h = word.count('H')
    if h < 273 or not (new_class(word) or sufficient(word)):
        return previous.fast(word)
    trial = retained.direct(word)
    if passes(word, score(word, trial), (3, 4)):
        return trial
    path = max((trial, previous.fast(word)), key=lambda p: score(word, p))
    if h >= 512 and not passes(word, score(word, path), (3, 4)):
        return retained.improve(word, path)
    return path


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
