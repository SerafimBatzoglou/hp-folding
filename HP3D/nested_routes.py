
"""A second return between the two outer H's. See NESTED_ROUTES.md."""
from functools import partial

import flag_cycles
from fold import score
from halo import allowance
from shelf import stats
import shells
import sliding_rows as rows
import three_routes as old
from three_routes import RATIO, passes, upper, partition

choose = partial(old.choose, nested=True)
face = partial(old.face, nested=True)


def local(word, w, s):
    return rows.place(word, w, s, 0, partition, choose, face)


def block(word, w, s):
    return max((old.block(word, w, s), local(word, w, s)), key=lambda p: score(word, p))


def new_class(word):
    h, g, r, ell = stats(word)
    bound = 20*h-2*g-3*(r+ell)-allowance(g, r, ell)
    return bool(h and 4529179*h-4090000*g-4277500*r >= 187500*bound)


def covered(word):
    return new_class(word) or old.covered(word)


def fast(word):
    prior = old.fast(word)
    if word.count('H') < 512 or not new_class(word) or passes(word, score(word, prior), (3, 4)):
        return prior
    ids = [i for i, a in enumerate(word) if a == 'H']
    trial = flag_cycles.piece(word, ids, block)
    return max((prior, trial), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
