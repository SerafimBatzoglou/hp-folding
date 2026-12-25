"""Finer interval prices for the mixed FCC strip. See REFINED.md."""

import lookahead
import shells
from fold import score, split
from lookahead import fast, strip


def sufficient(word):
    """A sufficient 3/4 test for strip(word)."""
    _, gs, _ = split(word)
    if len(gs) < 168:
        return False
    g, r, long = lookahead.counts(gs)
    return 126*g-493*r+135*long >= 80*(len(gs)+1)+31268


def solve(word):
    """All lengths. The exact fallback can be prohibitively expensive."""
    path = fast(word)
    if shells.passes(word, score(word, path), (1477, 2000)):
        return path
    return shells.exact(word)


if __name__ == '__main__':
    import sys
    word = sys.argv[1]
    path = solve(word)
    print(score(word, path), path)
