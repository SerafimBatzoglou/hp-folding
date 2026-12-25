"""Average positive group size 20, with arbitrary spacings and long gaps."""

from fold import score
import guarded
import large_groups as previous
from overlap import passes
from profile_triples import block
import retained
import shells
import surface_shift
import vacancy


def new_class(word):
    groups, _, _ = retained.groups(word)
    return 'H' in word and sum(n for _, n in groups) >= 20*len(groups)


def covered(word):
    return new_class(word) or previous.covered(word)


def fast(word):
    h = word.count('H')
    if h < 273 or not new_class(word):
        return previous.fast(word)
    trial = retained.direct(word)
    if passes(word, score(word, trial), (3, 4)):
        return trial
    path = max((trial, previous.fast(word)), key=lambda p: score(word, p))
    if h < 512 or passes(word, score(word, path), (3, 4)):
        return path
    return vacancy.improve(word, path, surface_shift.direct, block)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
