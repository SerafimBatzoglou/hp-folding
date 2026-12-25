"""Carry a positive gap over the outer row of a thick FCC sheet."""

from fractions import Fraction as F
from itertools import groupby

import braid
from braid import RATIO, passes, upper
import crossing
from fold import score, split
import rail_sheet as rail
from ridge_slots import allowance
import shells


def plan(word, p):
    return rail.plan(word, p, spans=True)


def choose(word):
    # The zero tangent gives the count theorem even if a row has no holes.
    return max((plan(word, p)[1] for p in (0, *rail.PRICES)), key=rail.lower)


def statistics(gs):
    """Charge internal H runs. The last group receives a bounded end credit."""
    parts = [(pos, list(block)) for pos, block in groupby(gs, bool)]
    d = holes = 0
    free = True
    for i in range(1, len(parts)-1):
        if parts[i][0]:
            continue
        size = len(parts[i][1])+1
        prev = parts[i-1][1]
        used = 3 if prev[-1] == 1 else 5
        if free and len(prev) >= 2 and size > used:
            d += 1
            holes += (size-used) % 2
            free = True
        elif free:
            holes += size % 2
            free = size > 2
        elif size == 2:
            holes += 2
        else:
            holes += 1+(size-3) % 2
            free = size > 3
    final = next((group for pos, group in reversed(parts) if pos), ())
    d += int(len(final) >= 2)
    return d, holes


def estimate(h, g, r, gs):
    d, holes = statistics(gs)
    return F(17*(h-g)+21*(r+d)-15*holes, 4)


def new_class(word):
    h = word.count('H')
    if not h:
        return False
    gs = split(word)[1]
    g = sum(m > 0 for m in gs)
    ell = sum(m > 1 for m in gs)
    r = sum(pos for pos, _ in groupby(gs, bool))
    bound = 20*h-2*g-3*(r+ell)-allowance(g, r, ell)
    strip = F(max(734*h-113*g-122*r, 744*h-138*g-145*r), 200)
    target = F(3*bound, 16)+F(h, 10**6)
    if max(strip, estimate(h, g, r, gs), estimate(h, g, r, gs[::-1])) >= target:
        return True
    return any(rail.lower(choose(s)) >= target for s in (word, word[::-1]))


def covered(word):
    return new_class(word) or braid.covered(word)


def fast(word):
    if 'H' in word:
        path = max((rail.direct(word, choose(word)), rail.direct(word[::-1], choose(word[::-1]))[::-1]),
                   key=lambda w: score(word, w))
        if passes(word, score(word, path), (3, 4)):
            return path
        if word.count('H') >= 473 and new_class(word):
            path = max((path, crossing.guarded_strip(word)), key=lambda w: score(word, w))
            if passes(word, score(word, path), (3, 4)):
                return path
        return max((path, braid.fast(word)), key=lambda w: score(word, w))
    return braid.fast(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
