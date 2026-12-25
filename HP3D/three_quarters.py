"""Fold a linear HP chain on the 12-neighbor FCC lattice. See THREE_QUARTERS.md."""
import fourth_run
import core_band
import flag_cycles
from fold import score
import shells

RATIO = (3, 4)


def dyadic(word):
    """The proof construction, without shortcuts or the exact correction."""
    indices = [i for i, c in enumerate(word) if c == 'H']
    return flag_cycles.piece(word, indices, core_band.block)


def sufficient(word, path):
    return core_band.passes(word, score(word, path), RATIO)


def fast(word):
    """Start with fourth_run.fast and test every required scale if needed."""
    previous = fourth_run.fast(word)
    if word.count('H') < 512 or sufficient(word, previous):
        return previous
    return max((previous, dyadic(word)), key=lambda path: score(word, path))


def solve(word):
    """All lengths. The exact correction can be prohibitively expensive."""
    path = fast(word)
    if sufficient(word, path):
        return path
    return shells.exact(word)
