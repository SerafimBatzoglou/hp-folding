"""Raise the unrestricted target using the same walks. See INTERNAL_PAIR.md."""

from cross_slab import covered, fast
from fold import score
from overlap import passes
import shells

RATIO = (464, 625)


def solve(word):
    """All lengths, subject to the expensive bounded-H fallback."""
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, RATIO):
        return path
    return shells.exact(word)
