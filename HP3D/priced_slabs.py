"""Use all three slab comparisons. See PRICED_SLABS.md."""

from slab_mix import covered, fast, passes, upper
from fold import score
import shells

RATIO = (2981, 4000)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
