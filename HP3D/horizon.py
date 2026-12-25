"""Use longer histories for the pairing phase, and compete against a strip and a slab."""

from itertools import groupby

import cross_slab
from fold import score, split
import guarded
import lookahead
from overlap import passes
import restore
import shells
import windows

HISTORY = 12


def predictions(gs, history=HISTORY):
    return windows.predictions(gs, evaluate=restore.margin, history=history)


def sheet(word, w, t, data=None, history=HISTORY):
    return restore.sheet(word, w, t, data, history=history)


def block(word, w, t, data, history=HISTORY):
    candidates = [sheet(word, w, t, data, history), cross_slab.slab(word)]
    if word.count('H') >= 369:
        candidates.append(lookahead.guarded(word))
    return max(candidates, key=lambda p: score(word, p))


def mixed(gs):
    if not gs or 1 in gs:
        return False
    runs = iter(groupby(gs, bool))
    n = a = b = 0
    for pos, run in runs:
        if not pos:
            return False
        size = sum(1 for _ in run)
        zeros = sum(1 for _ in next(runs, (False, ()))[1])
        if (size, zeros) == (1, 46):
            if not a:
                return False
            b += 1
        elif size in (10, 11) and zeros == 1:
            if b:
                if b < 3 or not 4*b <= 3*a <= 6*b:
                    return False
                n = a = b = 0
            if a and size != n:
                return False
            n, a = size, a+1
        else:
            return False
    return b >= 3 and 4*b <= 3*a <= 6*b


def new_class(word):
    _, gs, _ = split(word)
    if mixed(gs):
        return True
    values = list(predictions(gs))
    return bool(values) and 10000*sum(values) >= (len(gs)+1)*len(values)


def covered(word):
    return restore.covered(word) or new_class(word)


def fast(word):
    best = restore.fast(word)
    if word.count('H') < 512 or passes(word, score(word, best), (3, 4)):
        return best
    return windows.improve(word, best, block)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, guarded.RATIO):
        return path
    return shells.exact(word)
