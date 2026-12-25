"""Three-quarter tests by positive gaps, long gaps and unmatched longs. BALANCE.md."""

from contract import scan
import contour
from fold import score, split
from lookahead import strip
from pivot import pivot
from borrow import borrow
import shells


def counts(word):
    _, gaps, _ = split(word)
    return (word.count('H'), sum(k > 0 for k in gaps),
            sum(k > 1 for k in gaps), len(scan(gaps, False)))


def covered(h, g, long, d):
    """3/4 for solve. The exact branch can be very expensive."""
    return (250*g <= 37*h or 2500*d <= 129*h or
            520*g + 500*d <= 105*h or 40*d <= 13*long or
            100*d <= 3*h + 20*long or 100*d <= 2*h + 25*long or
            1000*long >= 357*h or 473000*g + 216000*(long-d) >= 289003*h)


def sufficient(word):
    """3/4 for direct, with no exact search."""
    h, g, long, d = counts(word)
    return h >= 169 and (1309905*long > 467503*h + 222440758 or
                         473*g + 216*(long-d) >= 289*h + 13634)


def direct(word):
    """Three linear-time candidates for the finite test."""
    if word.count('H') < 169:
        raise ValueError('Need at least 169 H sites')
    return max((make(word) for make in (pivot, strip, borrow)),
               key=lambda path: score(word, path))


def fast(word):
    """Skip the bounded-H fallback."""
    path = contour.fast(word)
    if sufficient(word) and not shells.passes(word, score(word, path), (3, 4)):
        return max((path, direct(word)), key=lambda p: score(word, p))
    return path


def solve(word):
    path = fast(word)
    ratio = (3, 4) if covered(*counts(word)) else (1477, 2000)
    if shells.passes(word, score(word, path), ratio):
        return path
    return shells.exact(word)
