"""All-word certificate using the price of overlapping positive triples."""

from fold import score
from overlap import passes
import shells
from joint_bonus import covered, fast

RATIO = (1489, 2000)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
