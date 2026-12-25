"""All-length HP approximation using both ordered matchings. See COUPLED.md."""

from cascade import covered, fast
from fold import score
from overlap import passes
import shells

RATIO = (14813, 20000)


def solve(word):
    """Use fast alone to avoid the potentially expensive bounded-H fallback."""
    path = fast(word)
    ratio = (3, 4) if covered(word) else RATIO
    if passes(word, score(word, path), ratio):
        return path
    return shells.exact(word)
