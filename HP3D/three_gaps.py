"""Three positive gaps per group, with arbitrary HH stretches. See THREE_GAPS.md."""

from fold import score
import group_size as previous
import guarded
import octahedral
from overlap import passes
import retained
import shells

DEDUCTION = 1500+25*127+118*200
PIECE = 1500+25*134+200


def cost(n):
    """Either keep the whole group or remove floor(n/3) bare rows."""
    return min(750*(1 if n < 3 else n-3), PIECE-391*(n//3))


def counts(word):
    groups, _, ell = retained.groups(word)
    return (word.count('H'), sum(n for _, n in groups), len(groups), ell,
            sum(cost(n) for _, n in groups))


def lower(word):
    h, g, r, ell, debit = counts(word)
    if h < 273:
        return 0
    raw = 750*h-147*g-debit-DEDUCTION
    return max(previous.lower(word), (raw+199)//200)


def sufficient(word):
    return word.count('H') >= 273 and 4*lower(word) >= 3*octahedral.upper(word)


def test(h, g, r, ell, debit):
    gain = 225*r-2*debit
    return h > 0 and (10*gain >= 743*g or 200*(gain+225*ell-144*g) >= h)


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
