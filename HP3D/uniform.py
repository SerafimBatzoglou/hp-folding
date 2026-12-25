"""Every linear FCC string at 3719/5000, with the earlier three-quarter cases."""

from fold import score
from isolated_hh import covered, fast
from overlap import passes
import shells

RATIO = (3719, 5000)


def solve(word):
    """Obtain the all-length guarantee. Use fast to omit the expensive fallback."""
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
