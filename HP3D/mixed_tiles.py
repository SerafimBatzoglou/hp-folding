"""A two-inequality test for freely mixing return paths of different lengths."""

from math import isqrt

import flag_cycles
from fold import score, split
import guarded
import lookahead
from overlap import passes
import retained
import shells
import strip_gate
import widening

PRICES = ((375, -1466, 353, 364), (993, -3550, 255, 624))
ROWS = strip_gate.TILES+(widening.TILE,)


def limit(h):
    return 15000+isqrt(160000*h)//h.bit_length() if h else 0


def shortfall(m, g, r, t):
    return max(0, *(-((k*t+a*m+b*g+c*r)//k) for k, a, b, c in PRICES))


def tile(flags, rows):
    """Check a literal list returning to phase zero with predecessor zero."""
    if not flags or flags[-1] != 1 or not rows or len(rows) % 2 or rows[-1] != 0:
        return False
    if any(x not in (0, 1) for x in flags):
        return False
    t = pos = prev = 0
    for i, j in enumerate(rows):
        if not 0 <= j < retained.N:
            return False
        k, masks = retained.catalogue()[j]
        if pos+k > len(flags):
            return False
        mask = sum(x << a for a, x in enumerate(flags[pos:pos+k-1]))
        if mask not in masks:
            return False
        pay = lookahead.credit(i % 2, j, bool(flags[pos-1]))[prev]
        if pay == 255:
            return False
        t += pay
        pos += k
        prev = j
    g = sum(flags)
    r = sum(flags[i-1] > x for i, x in enumerate(flags))
    return pos == len(flags) and shortfall(pos, g, r, t+g) == 0


def deficit(flags, *, extra=None):
    m = len(flags)+1
    g = sum(flags)
    r = sum(b and (i == 0 or not flags[i-1]) for i, b in enumerate(flags))
    target = strip_gate.price(m, g, r)
    def cost(t):
        d = min(max(0, target-200*t),
                max(436*m-129*t, abs(43*g-18*m), abs(43*r-6*m)),
                shortfall(m, g, r, t))
        return min(d, extra(m, g, r, t)) if extra else d
    d = cost(widening.rate(flags))
    return min(d, cost(widening.rate(flags[::-1]))) if d else 0


def new_class(word):
    flags = [int(g > 0) for g in split(word)[1]]
    return 'H' in word and strip_gate.qualifies(flags, deficit)


def covered(word):
    return flag_cycles.covered(word) or new_class(word)


fast = widening.fast


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
