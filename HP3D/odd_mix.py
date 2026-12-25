"""A common-scale mixture using a six-layer slab and five surface shifts."""

from math import isqrt
from fractions import Fraction

import core_returns
import flag_cycles
from fold import score
import odd_slab
from ridge_slots import allowance
from shelf import stats
import shells
import squeeze
from squeeze import RATIO, passes, upper

ODD = 668734
SHIFT = {
    (4, 1, 0, 9, 1, 3, 0, 0): 38310,
    (5, 1, 0, 12, 0, 5, 2, 2): 110838,
    (12, 0, 2, 3, 0, 3, 3, 0): 60769,
    (6, 0, 1, 7, 1, 8, 4, 0): 54222,
    (10, 0, 2, 4, 0, 5, 5, 0): 67127,
}
RATE = 457602, 100000


def local(word, *, forced=None):
    h = word.count('H')
    W = 1+isqrt(h)
    reserve = W+8+h//isqrt(W)
    tiles = odd_slab.layout(word[:max(0, len(word)-reserve)])
    if len(tiles) < 8:
        return [(0, 0, j) for j in range(len(word))]
    k, D, faces = odd_slab.split(tiles, local=True)
    n = tiles[-1][1]+len(tiles[-1][2])-tiles[k+2][1]
    assert n <= D == tiles[k][1]
    w, offset, dz = odd_slab.choose(faces, D, W) if forced is None else forced
    assert isqrt(W) <= w <= W
    path = odd_slab.build(word, tiles, k, w, offset, dz)
    return core_returns.exit_row(word, path, n, tiles[-1][2][-1], w, offset, dz)


def block(word, w, t):
    return max((local(word), core_returns.block(word, w, t)), key=lambda p: score(word, p))


def new_class(word):
    h, g, r, ell = stats(word)
    u4 = 20*h-2*g-3*(r+ell)-allowance(g, r, ell)
    slack = 16*Fraction(*RATE)*(h-g-r)-3*u4
    return h > 0 and 10**6*slack >= 16*h


def covered(word):
    return new_class(word) or squeeze.covered(word)


def fast(word):
    prior = squeeze.fast(word)
    if (word.count('H') < 512 or not new_class(word)
            or passes(word, score(word, prior), (3, 4))):
        return prior
    ids = [i for i, c in enumerate(word) if c == 'H']
    path = flag_cycles.piece(word, ids, block)
    return max((path, prior), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
