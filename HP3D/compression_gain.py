"""Use both row orientations of compressed HH chains in the common competition."""

import deep_return
from deep_return import covered, passes, upper
import flag_cycles
from fold import score
import odd_mix
import shells
import squeeze

RATIO = 933, 1250


def block(word, w, t):
    return max((squeeze.local(word, w), odd_mix.block(word, w, t)), key=lambda p: score(word, p))


def fast(word):
    path = deep_return.fast(word)
    if word.count('H') < 512 or passes(word, score(word, path), RATIO):
        return path
    ids = [i for i, a in enumerate(word) if a == 'H']
    extra = flag_cycles.piece(word, ids, block)
    return max((path, extra), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    val = score(word, path)
    if passes(word, val, (3, 4)) or (not covered(word) and passes(word, val, RATIO)):
        return path
    return shells.exact(word)
