"""A strip estimate for arbitrary HH separations from eleven up. See ADAPTIVE.md."""
from functools import cache
from pathlib import Path

import crossing
from fold import score
import partial_cover as old
from partial_cover import RATIO, block, passes, upper
import shells


@cache
def prices():
    path = Path(__file__).with_name('adaptive_values.txt')
    return {s: int(c) for s, c in map(str.split, path.read_text().splitlines())}


def best(bits):
    return old.best(bits, extra=prices())


def margin(word):
    return old.margin(word, extra=prices())


def direction(word):
    h = word.count('H')
    amount, sign = margin(word)
    return sign if h and amount >= h-10000 else 0


def covered(word):
    return bool(direction(word)) or old.covered(word)


def fast(word):
    if word.count('H') >= 473 and (sign := direction(word)):
        path = crossing.guarded_strip(word[::sign])[::sign]
        if passes(word, score(word, path), (3, 4)):
            return path
        return max((path, old.fast(word)), key=lambda p: score(word, p))
    return old.fast(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
