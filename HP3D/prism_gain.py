"""Compare the six-layer returns with all older cores. See PRISM_GAIN.md."""

from fold import score
import prism_rows
from prism_rows import block, covered, passes, upper
import shells

RATIO = 747, 1000


def fast(word):
    return prism_rows.fast(word, ratio=RATIO)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
