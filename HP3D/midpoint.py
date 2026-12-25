"""Price a strip with the midpoint of two earlier price tables. See MIDPOINT.md."""

import balance
from fold import score
from lookahead import strip
from pivot import pivot
from shelf import stats
import shells


def sufficient(word):
    """Sufficient for direct to score at least 3/4 of optimum."""
    h, g, r, long = stats(word)
    return h >= 169 and (7940700*long > 2767749*h+1347738113 or
                         6*g+183*r+675*long > 246*h+112118)


def direct(word):
    if word.count('H') < 169:
        raise ValueError('Need at least 169 H sites')
    return max((pivot(word), strip(word)), key=lambda path: score(word, path))


def fast(word):
    path = balance.fast(word)
    if sufficient(word) and not shells.passes(word, score(word, path), (3, 4)):
        return max((path, direct(word)), key=lambda p: score(word, p))
    return path


def covered(h, g, long, d):
    return 5000*long >= 1743*h or balance.covered(h, g, long, d)


def solve(word):
    """Polynomial time with a potentially very expensive exact fallback."""
    path = fast(word)
    ratio = (3, 4) if covered(*balance.counts(word)) else (739, 1000)
    return path if shells.passes(word, score(word, path), ratio) else shells.exact(word)
