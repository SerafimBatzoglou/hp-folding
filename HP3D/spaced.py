
"""Strip bounds depending jointly on the spacing and the positive group size."""

from functools import cache
from pathlib import Path

import flank
from fold import score
import guarded
import joint
from overlap import passes
import retained
import shadow
import shells

# Minimum spacing, B, surplus constant, terminal loss from SPACED.
PRICES = ((9, 1, 1, 1461), (10, 5, 1, 1483), (11, 5, 13, 1581),
          (12, 5, 26, 1604), (12, 9, 2, 1585), (15, 5, 41, 1750), (15, 9, 14, 1716))
direct = retained.direct


@cache
def intervals():
    path = Path(__file__).with_name('spaced_intervals.txt')
    return tuple(tuple(map(int, s.split())) for s in path.read_text().splitlines())


def residual(j, z, u):
    if z < 2 or u < 1:
        raise ValueError('Require at least two zeros and one positive')
    if z > 324:
        z = 105+(z-105) % 220
    extra = max(0, (u-22)//6)
    return intervals()[323*j+z-2][u-6*extra-1]+84*extra


def margins(word):
    """Yield group count, predicted surplus, certified finite surplus, scaled by 48."""
    for text in (word, word[::-1]):
        runs, tail, ell = retained.groups(text)
        r = len(runs)
        if not r:
            return
        initial, count = runs[0]
        for j, (d, _, _, end) in enumerate(PRICES):
            for front in sorted({max(2, initial), max(d, initial)}):
                runs[0] = (front, count)
                raw = 27*ell+joint.optimize(runs, j, price=residual)
                trim = 720*(front > initial)+832*(tail > 0)
                yield r, raw, raw-5676-end-48*trim


def finite(word):
    return word.count('H') >= 273 and any(net >= 0 for _, _, net in margins(word))


def new_class(word):
    return any(10*raw >= r for r, raw, _ in margins(word))


def covered(word):
    return new_class(word) or shadow.covered(word)


def fast(word):
    # A single strip may already settle the comparison.
    h = word.count('H')
    trial = None
    if h >= 273 and (new_class(word) or finite(word)):
        r = len(retained.groups(word)[0])
        if h >= 154*r+545:
            trial = flank.flank(word)
        else:
            trial = direct(word)
        if passes(word, score(word, trial), (3, 4)):
            return trial
    best = shadow.fast(word)
    if trial is not None and score(word, trial) > score(word, best):
        return trial
    return best


def solve(word):
    """Full portfolio with a potentially expensive exact bounded-H fallback."""
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, guarded.RATIO):
        return path
    return shells.exact(word)
