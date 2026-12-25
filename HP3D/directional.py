"""Use the strip mixtures, successive safe targets and coupled matching bounds."""

from fold import score
from overhang import covered, fast
from overlap import passes
import shells

RATIO = (297, 400)


def solve(word):
    """Every length, with the potentially expensive bounded-H branch."""
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, RATIO):
        return path
    return shells.exact(word)
