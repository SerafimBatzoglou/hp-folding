"""A strip penalty only for the groups of one or two positive gaps. See SMALL_GROUPS.md."""
import bridge_credit
import bridge_runs as old
from bridge_runs import RATIO, passes, upper
from fold import score
from halo import allowance
from run_stacks import counts
import shared_rows
import shells

LOSS = 457185


def terms(data):
    ones = data[-1]
    return sum(u <= 2 for u in ones), sum(max(0, (u-33)//6) for u in ones)


def price(word):
    data = counts(word)
    h, g = data[:2]
    small, packs = terms(data)
    return 720*h-75*g-300*small+530*packs


def new_class(word):
    data = counts(word)
    h, g, r, long = data[:4]
    small, packs = terms(data)
    margin = 225*(r+long)-600*small+1060*packs+75*allowance(g, r, long)
    return h > 0 and 1000*margin >= 60001*h


def covered(word):
    return new_class(word) or old.covered(word)


def block(word, w, t):
    """Core option for use in the common-scale comparison."""
    prior = shared_rows.block(word, w, t)
    if word.count('H') < 1000:
        return prior
    return max((prior, bridge_credit.direct(word)), key=lambda p: score(word, p))


def fast(word):
    if word.count('H') >= 1000 and new_class(word):
        trial = bridge_credit.direct(word)
        if passes(word, score(word, trial), (3, 4)):
            return trial
        return max((trial, old.fast(word)), key=lambda p: score(word, p))
    return old.fast(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
