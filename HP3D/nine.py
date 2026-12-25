"""Price short HH separations and redistribute long P gaps. See NINE.md."""
from functools import cache
from pathlib import Path

import adaptive
import crossing
from fold import score
import nested_routes as old
from nested_routes import RATIO, block, passes, upper
import partial_cover
import shells


@cache
def prices():
    path = Path(__file__).with_name('nine_values.txt')
    return {w: int(v) for w, v in map(str.split, path.read_text().splitlines())}


def best(bits):
    return partial_cover.best(bits, extra=adaptive.prices(), nine=prices())


def margin(word):
    return partial_cover.margin(word, extra=adaptive.prices(), nine=prices())


def direction(word):
    h = word.count('H')
    amount, sign = margin(word)
    return sign if h and 100*(amount+10000) >= h else 0


def covered(word):
    return bool(direction(word)) or old.covered(word)


def fast(word):
    if word.count('H') >= 473 and (sign := direction(word)):
        trial = crossing.guarded_strip(word[::sign])[::sign]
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
