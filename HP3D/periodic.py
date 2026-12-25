"""Use both directions of the mixed strip. See PERIODIC.md."""

import lookahead
import refined
import shells
from fold import score, split


def sixteen(word):
    """Count-only 3/4 test for the two repeated 29-gap patterns."""
    _, gs, _ = split(word)
    n, remainder = divmod(len(gs), 29)
    if remainder or 27*sum(q >= 2 for q in gs)-153*n < 5697:
        return False
    bits = list(map(bool, gs))
    pattern = ([False]*13+[True]*16)*n
    return bits == pattern or bits[::-1] == pattern


def better(gs):
    a = lookahead.plan(gs)[1]
    b = lookahead.plan(gs[::-1])[1]
    return max(a, b), b > a


def sufficient(word):
    """Test the exact prefix scores in both directions on arbitrary strings."""
    _, gs, _ = split(word)
    if len(gs) < 168:
        return False
    g, r, long = lookahead.counts(gs)
    return 16*better(gs)[0]+66*g+27*(r+long)-52*(len(gs)+1) >= 5661


def construct(word):
    _, gs, _ = split(word)
    if len(gs) < 168:
        raise ValueError('Need at least 169 H sites')
    if better(gs)[1]:
        return lookahead.strip(word[::-1])[::-1]
    return lookahead.strip(word)


def fast(word):
    path = refined.fast(word)  # Already includes the forward strip.
    if word.count('H') < 169:
        return path
    return max((path, lookahead.strip(word[::-1])[::-1]), key=lambda p: score(word, p))


def solve(word):
    """The bounded-H exact fallback can be prohibitively expensive."""
    path = fast(word)
    if shells.passes(word, score(word, path), (1477, 2000)):
        return path
    return shells.exact(word)
