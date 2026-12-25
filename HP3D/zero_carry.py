"""Transfer unfinished HH steps. See ZERO_CARRY.md and LONG_CREDIT.md."""

from functools import cache
from pathlib import Path

import flank
from fold import score
import guarded
import interval_gain
import joint
from overlap import passes
import retained
import shells

# Price file stem, minimum spacing used in the corollary, terminal deduction.
TABLES = (('sd9', 9, 2146), ('sd10', 10, 2125), ('sd12', 12, 2161),
          ('sd13', 15, 2144), ('qd8', 8, 2122), ('qd9', 9, 2129),
          ('qd10', 10, 2148), ('qd12', 12, 2142), ('qd15', 15, 2196),
          ('c2d9', 9, 2158),
          # Additional tables for the 31% comparison in LONG_CREDIT.
          ('lc8', 8, 2116), ('lc9', 9, 2119), ('lc10', 10, 2141),
          ('lc11', 11, 2173), ('lc12', 12, 2172), ('lc13', 13, 2195),
          ('lc15', 15, 2138), ('lc17', 17, 2099))
SIZES = ((8, 8, 34), (9, 11, 34), (10, 12, 34), (11, 13, 35),
         (12, 13, 35), (13, 14, 35), (15, 14, 34), (17, 15, 34))
direct = retained.direct


@cache
def intervals():
    file = Path(__file__).with_name('zero_carry_intervals.txt')
    return tuple(tuple(map(int, t.split())) for t in file.read_text().splitlines())


def residual(j, z, u):
    if z < 2 or u < 1:
        raise ValueError('Need at least two HH steps and a positive gap')
    if z > 128:
        z = 101+(z-101) % 28
    extra = max(0, (u-22)//6)
    return intervals()[127*j+z-2][u-1-6*extra]+84*extra


def margins(word):
    """Groups, surplus in 48ths, and surplus after the finite end costs."""
    for text in (word, word[::-1]):
        # List groups in reverse order of strip processing. A pair (z,u)
        # contributes u positive gaps and THEN z zeros on the actual strip.
        runs, front, ell = retained.groups(text)
        if not runs:
            return
        last, size = runs[0]
        for j, (_, d, terminal) in enumerate(TABLES):
            for tail in sorted({max(last, 2), max(last, d)}):
                runs[0] = tail, size
                raw = 27*ell+joint.optimize(runs, j, price=residual)
                trim = 720*(front > 0)+520*(tail > last)+104*(tail-last > 15)
                yield len(runs), raw, raw-terminal-5676-48*trim


def finite(word):
    """The retained strip alone suffices at this length."""
    return word.count('H') >= 273 and any(net >= 0 for _, _, net in margins(word))


def new_class(word):
    return any(value >= r for r, value, _ in margins(word))


def size_test(word):
    """All orders of both size ranges in LONG_CREDIT, including either tail."""
    pairs = retained.groups(word)[0]
    return any(all((not i or z >= d) and (u <= small or u >= large)
                   for i, (z, u) in enumerate(pairs)) for d, small, large in SIZES)


def covered(word):
    return size_test(word) or new_class(word) or interval_gain.covered(word)


def fast(word):
    h = word.count('H')
    trial = None
    if h >= 273 and (new_class(word) or finite(word)):
        r = len(retained.groups(word)[0])
        trial = flank.flank(word) if h >= 154*r+545 else direct(word)
        if passes(word, score(word, trial), (3, 4)):
            return trial
    path = interval_gain.fast(word)
    if trial is not None and score(word, trial) > score(word, path):
        return trial
    return path


def solve(word):
    """All lengths, using the bounded-H exact fallback when necessary."""
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
