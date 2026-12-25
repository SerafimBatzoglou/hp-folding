"""An extended dictionary of gap patterns. See RENEWAL.md."""
from functools import cache
from pathlib import Path

import crossing
from fold import score, split
import moving_cuts
import small_groups as old
from small_groups import RATIO, passes, upper
import shells


@cache
def prices():
    path = Path(__file__).with_name('renewal_values.txt')
    return {s: int(v) for s, v in map(str.split, path.read_text().splitlines())}


def accepts(gaps):
    return moving_cuts.accepts(gaps, table=prices(), maxlen=53)


def direction(word):
    gaps = split(word)[1]
    if accepts(gaps):
        return 1
    if accepts(gaps[::-1]):
        return -1
    return 0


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
