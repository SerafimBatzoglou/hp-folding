
"""Optimize the grouping of arbitrary positive-gap runs. See JOINT.md."""

from functools import cache
from pathlib import Path

from fold import score
import overlap
import retained

# Minimum spacing, low and high group size, second allowed range, end charge.
REGIONS = (
    (4, 4, 7, 27, 1015),
    (6, 3, 8, 33, 1453),
    (7, 4, 10, 28, 1238),
    (9, 4, 13, 30, 1323),
    (10, 3, 11, 30, 1470),
    (11, 4, 14, 29, 1477),
    (16, 4, 16, 30, 1799),
)


@cache
def data():
    path = Path(__file__).with_name('joint_guarantees.txt')
    return [tuple(map(int, row.split())) for row in path.read_text().splitlines()]


def residual(table, z, u):
    """Certified gain in units of 1/48, including the period extensions."""
    if z < 2 or u < 1:
        raise ValueError('Need z >= 2 and u >= 1')
    if z > 156:
        z = 121+(z-121) % 36
    extension = max(0, (u-22)//6)
    return data()[155*table+z-2][u-6*extension-1]+84*extension


def optimize(runs, table, *, price=residual):
    """Best signed residual over all partitions, before the global 27*l."""
    if not runs:
        return 0
    if runs[0][0] < 2:
        raise ValueError('Pad the first zero run to at least two')
    # A new interval can begin at each (z,u) with z>=2. Its first zero
    # run is exempt from both the interior conversion and its charge.
    recent = []
    long = [None]*6
    best = mass = offset = 0
    for z, u in runs:
        extra = z//2
        offset += 27-180*z+162*extra
        if z >= 2:
            recent.append((mass+extra, z, best-offset))
        mass += u+extra
        while recent and mass-recent[0][0] >= 22:
            a, width, credit = recent.pop(0)
            for t in range(6):
                base = 22+(t-a-22) % 6
                v = credit+price(table, width, base)-14*(a+base)
                if long[t] is None or long[t] < v:
                    long[t] = v
        ready = long[mass % 6]
        choices = [] if ready is None else [ready+14*mass]
        choices.extend(c+price(table, d, mass-a) for a, d, c in recent)
        best = offset+max(choices)
    return best


def bounds(word):
    """Yield number of groups, guaranteed residual and end charge in each case."""
    runs, tail, long = retained.groups(word)
    if not runs:
        return
    first, u = runs[0]
    for z in sorted({first, max(16, first)}):
        if z < 2:
            continue
        runs[0] = z, u
        pad = 720*(z > first)+832*(tail > 0)
        for table, (*_, charge) in enumerate(REGIONS):
            value = optimize(runs, table)+27*long
            yield len(runs), value, 5676+48*pad+charge


def finite(word):
    """Cheap sufficient condition for the direct walk to attain 3/4."""
    return word.count('H') >= 273 and any(
        value >= loss for order in (word, word[::-1]) for _, value, loss in bounds(order))


def new_class(word):
    """Sufficient condition for the all-length algorithm."""
    return any(5*value >= groups for order in (word, word[::-1])
               for groups, value, _ in bounds(order))


def covered(word):
    return overlap.covered(word) or new_class(word)


direct = overlap.direct
fast = overlap.fast


def solve(word):
    path = fast(word)
    ratio = (3, 4) if covered(word) else (7403, 10000)
    if overlap.passes(word, score(word, path), ratio):
        return path
    return overlap.shells.exact(word)
