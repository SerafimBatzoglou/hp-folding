"""A variable cut inside each positive group. See SPLITS.md."""

from itertools import groupby
import arches
from fold import score, split


# Rows for 7 through 15 positives. Columns for 9 through 15 zeros and >=16.
TABLE = (
    (-327, -141, -111, -72, -41, -1, -24, -188),
    (-61, 12, 46, 58, 84, 125, 106, 11),
    (-5, 68, 124, 136, 117, 124, 151, 30),
    (-60, 13, 104, 116, 173, 189, 210, 85),
    (-145, 11, 57, 69, 81, 137, 103, 86),
    (-189, 7, 22, 51, 66, 126, 88, 61),
    (-189, 11, 11, 23, 35, 71, 83, 69),
    (-620, -489, -426, -353, -293, -185, -173, -126),
    (-819, -711, -641, -629, -636, -555, -591, -531),
)
START = 1697


def bonus(u, z):
    assert 7 <= u <= 15 and z >= 9
    copies = max(0, (z-56)//36)
    return TABLE[u-7][min(z, 16)-9]+144*copies-14*u-27+52*z


def lower(gs):
    """Lower bound on the ARCHES quantity T in this direction."""
    g = sum(k > 0 for k in gs)
    l = sum(k > 1 for k in gs)
    h = len(gs)+1
    runs = [(key, sum(1 for _ in part)) for key, part in groupby(gs, key=bool)]
    leading = runs[0][1] if runs and not runs[0][0] else 0
    trailing = (runs[-1][1] if runs and not runs[-1][0] else 0)+1
    groups = []
    for i, (positive, u) in enumerate(runs):
        if positive:
            groups.append((u, runs[i-1][1] if i else 0))
    result = 66*g+27*(len(groups)+l)-52*h
    if not groups:
        return result
    result += max(0, 52*(leading-17)-1728)
    result += max(0, 52*(trailing-22)-1728)
    # Values for selections ending outside / inside a selected stretch.
    off, on = 0, None
    for (prev, _), (u, z) in zip(groups, groups[1:]):
        valid = prev >= 5 and 7 <= u <= 15 and z >= 9
        extend = max(off-START, on) if on is not None else off-START
        off = max(off, on) if on is not None else off
        on = extend+bonus(u, z) if valid else None
    return result+(max(off, on) if on is not None else off)


def sufficient(word):
    _, gs, _ = split(word)
    return len(gs) >= 168 and max(lower(gs), lower(gs[::-1])) >= 5661


def construct(word):
    """Use the certified orientation. A failed test makes no promise."""
    _, gs, _ = split(word)
    if len(gs) < 168:
        raise ValueError('Use the strip from 169 H sites')
    if lower(gs) >= lower(gs[::-1]):
        return arches.arches(word)
    return arches.arches(word[::-1])[::-1]


def fast(word):
    import runtrade
    path = runtrade.fast(word)
    if sufficient(word):
        path = max((path, construct(word)), key=lambda p: score(word, p))
    return path


def solve(word):
    import runtrade
    path = runtrade.solve(word)
    if sufficient(word):
        path = max((path, construct(word)), key=lambda p: score(word, p))
    return path
