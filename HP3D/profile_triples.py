"""Use joint gap and matching rates for a larger triple allowance."""

from fold import score
import guarded
from overlap import passes
import retained
import rungs as previous
import shells
import surface_shift
import triple_rate
import vacancy


def new_class(word):
    h, _, _, _, t = triple_rate.counts(word)
    return h > 0 and 2000*t <= 13*h


def covered(word):
    return new_class(word) or previous.covered(word)


def block(word, w, t):
    choices = [guarded.block(word, w, t)]
    choices.extend(surface_shift.slab(word, key, local=True) for key in surface_shift.WEIGHTS)
    return max(choices, key=lambda path: score(word, path))


def fast(word):
    if word.count('H') < 273 or not new_class(word):
        return previous.fast(word)
    trial = retained.direct(word)
    if passes(word, score(word, trial), (3, 4)):
        return trial
    path = max((trial, previous.fast(word)), key=lambda p: score(word, p))
    if word.count('H') < 512 or passes(word, score(word, path), (3, 4)):
        return path
    return vacancy.improve(word, path, surface_shift.direct, block)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
