"""Two strip estimates for arbitrary positive gaps. See STRIP_PRICES.md."""

import balance
from fold import score
import midpoint
from midpoint import direct
from shelf import stats
import shells


def sufficient(word):
    """Sufficient for midpoint.direct to reach 3/4 without exact search."""
    h, g, r, long = stats(word)
    return h >= 169 and (1985175*long > 678468*h + 336974936 or
                         6*g + 183*r + 675*long > 240*h + 112136 or
                         -450*g + 21*r + 675*long > 84*h + 113084)


def covered(h, g, long, d):
    return 5000*long >= 1709*h or balance.covered(h, g, long, d)


def fast(word):
    path = midpoint.fast(word)
    if sufficient(word) and not shells.passes(word, score(word, path), (3, 4)):
        return max((path, direct(word)), key=lambda p: score(word, p))
    return path


def solve(word):
    """Use the potentially expensive exact fallback only on guard failures."""
    candidate = fast(word)
    ratio = (3, 4) if covered(*balance.counts(word)) else (1479, 2000)
    if shells.passes(word, score(word, candidate), ratio):
        return candidate
    return shells.exact(word)
