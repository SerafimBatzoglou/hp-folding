"""Direct three-quarter test using one PIVOT optimization. See ONE_STRIP.md."""

from balance import counts
from fold import score
from pivot import pivot as direct
from shelf import stats
import shells
import strip_prices


def sufficient(word):
    h, g, r, l = stats(word)
    if h < 99:
        return False
    return (381375*l > 125067*h+63410279 or
            18*g+3*r+675*l > 228*h+112172 or
            192*g-477*r+675*l > 276*h+112028 or
            6*g+183*r+675*l > 240*h+112136 or
            -204*g-57*r+675*l > 144*h+112904 or
            -450*g+21*r+675*l > 84*h+113084)


def covered(h, g, long, d):
    return 125*long >= 41*h or strip_prices.covered(h, g, long, d)


def fast(word):
    path = strip_prices.fast(word)
    if sufficient(word) and not shells.passes(word, score(word, path), (3, 4)):
        return max((path, direct(word)), key=lambda p: score(word, p))
    return path


def solve(word):
    """Polynomial time, with the bounded-H exact fallback of SHELLS."""
    candidate = fast(word)
    ratio = (3, 4) if covered(*counts(word)) else (37, 50)
    if shells.passes(word, score(word, candidate), ratio):
        return candidate
    return shells.exact(word)
