"""Guaranteed extra credit for long HH runs. See OVERHANG.md."""

from re import finditer

from fold import score
import internal_pair
from lookahead import strip as direct
import octahedral
from overlap import passes
from shelf import stats
import shells

RATIO = internal_pair.RATIO
PRICES = ((40, 320), (50, 500), (60, 740), (66, 1004),
          (70, 1310), (72, 1512), (73, 1615))
# CONTOUR depths 2 through 8, CROSS_SLAB, LOOKAHEAD.
# In units of 1/30000 the price is a per HH, c per positive, less b per group.
MIXTURES = (
    ((0, 260, 100, 168, 114, 61, 9, 207, 81), (135513, 178776, 8910)),
    ((38, 128, 100, 267, 0, 21, 2, 418, 26), (134931, 130173, 2860)),
    ((12, 200, 72, 251, 50, 25, 7, 308, 75), (134661, 152952, 8250)),
    ((0, 249, 83, 194, 108, 54, 0, 232, 80), (135318, 172794, 8800)),
    ((0, 297, 132, 144, 93, 34, 82, 126, 92), (135884, 199618, 10120)),
)


def bonus(z):
    """Tripled excess for z consecutive HH steps."""
    return max(0, max((a*z-c+19)//20 for a, c in PRICES))


def gross(word):
    """Tripled strip credit before the two end costs."""
    h = word.count('H')
    runs = [m.end()-m.start() for m in finditer('H+', word)]
    g = max(0, len(runs)-1)
    return 8*h+3*g+sum(bonus(m-1) for m in runs)


def lower(word):
    """Guaranteed score of direct for at least 169 H's."""
    return 0 if word.count('H') < 169 else (gross(word)-409+2)//3


def sufficient(word):
    return word.count('H') >= 169 and 4*lower(word) >= 3*octahedral.upper(word)


def new_class(word):
    h, g, r, ell = stats(word)
    gap = 16*gross(word)-9*(20*h-2*g-3*(r+ell))
    return h > 0 and 10*gap >= h


def covered(word):
    return new_class(word) or internal_pair.covered(word)


def fast(word):
    if sufficient(word):
        return direct(word)
    return internal_pair.fast(word)


def solve(word):
    """All lengths, with a potentially expensive bounded-H exact branch."""
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, RATIO):
        return path
    return shells.exact(word)
