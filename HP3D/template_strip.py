"""A 44-gap template on arbitrary retained H's. See TEMPLATE_STRIP.md."""

from fold import score, split
from overlap import passes
from shelf import stats
import octahedral
import shells
import skip_strip
from subsequence import direct


def copies(gaps, zeros=29, positives=15):
    """Maximum number of successive templates in one direction."""
    if min(zeros, positives) <= 0:
        raise ValueError('Both runs must be nonempty')
    n = len(gaps)
    i = count = 0
    while i < n:
        length = 0
        while i < n and length < zeros:
            length = 0 if gaps[i] else length+1
            i += 1
        if length < zeros:
            break
        for _ in range(positives):
            if i >= n:
                return count
            i += 1 if gaps[i] else 2
        if i <= n:
            count += 1
    return count


def number(word):
    gaps = split(word)[1]
    return max(copies(gaps), copies(gaps[::-1]))


def new_class(word):
    h, g, r, ell = stats(word)
    count = number(word)
    return count > 0 and 2959*count >= 3*(20*(h-1)-2*g-3*(r+ell))


def sufficient(word):
    """One five-shape walk meets the finite three-quarter comparison."""
    count = number(word)
    return count >= 3 and 4*(185*count-168) >= 3*octahedral.upper(word)


def covered(word):
    return new_class(word) or skip_strip.covered(word)


def fast(word):
    if sufficient(word):
        return direct(word)
    return skip_strip.fast(word)


def solve(word):
    """Polynomial time with the bounded-H fallback, as in SKIP_STRIP."""
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, skip_strip.RATIO):
        return path
    return shells.exact(word)
