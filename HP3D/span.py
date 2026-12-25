"""Combine diagonal contact credits, mixed slab estimates and wide layers. See SPAN.md."""

from fractions import Fraction as F
from math import lcm

import drift
import lift
import shelf
import shells
import slide
import trio
import vacancy
from diagonal import BLOCK
from fold import score, split

MIXTURES = (((4, 93), (8, 70)),
            ((2, 23), (3, 276), (6, 243)),
            ((2, 41), (4, 30)),
            ((2, 2267), (3, 588), (4, 1794), (6, 924)),
            ((2, 1829), (3, 588), (4, 2670), (6, 924)))
WIDTHS = range(6, 17, 2)


def average(mixture, func):
    return sum(w*func(k) for k, w in mixture)/F(sum(w for _, w in mixture))


def costs(mixture):
    slope = average(mixture, lambda k: 5-F(3, 2*k))
    worst = max(average(mixture, lambda k: F(shelf.residue(k, m % (2*k))[0], 2*k))
                for m in range(lcm(*(2*k for k, _ in mixture))))
    return slope, worst-1-slope


def floor_score(h, g, r, mixture, isolated=0):
    """At least 'isolated' internal H runs of length two. Defaults to no information."""
    if h == 0:
        return 0
    a, b = costs(mixture)

    def boundary(k):
        w = shelf.width(h, r, k)
        heights = -(-(h+k*(r+1))//(4*k*w))
        return (6*k-1)*(2*w+heights)+30*k-7

    bound = a*(h-g)-b*(r+1)-a+(b-a-1)*isolated-average(mixture, boundary)
    return max(0, -(-bound//1))


def sufficient(h, g, r, l, isolated=0):
    lower = max(floor_score(h, g, r, mix, isolated) for mix in MIXTURES)
    return shelf.sufficient(h, g, r, l) or 4*lower >= 3*((20*h-8-2*g-3*(r+l))//4)


def terms(w, t, n):
    yield from vacancy.terms(w, t, n)
    band = slide.band(w, t)
    for y in (0, 1):
        u = 2*y-1
        for z in range(n):
            if not 0 <= z-2*u < n:
                continue
            for x in band:
                if x+u in band:
                    yield -2, (lift.bit(y, z, x, w, vacancy.LONG),
                               lift.bit(y, z-u, x+u, w, vacancy.LONG),
                               lift.bit(y, z-2*u, x+u, w, BLOCK))


def sheet(word, w, t):
    return vacancy.sheet(word, w, t, terms)


def layers(word):
    lead, gs, tail = split(word)
    if lead == len(word):
        return [(0, 0, i) for i in range(lead)]
    shapes = [drift.bar(0)]+[drift.rectangle(w, 2) for w in WIDTHS]
    _, planes = drift.plan(gs, shapes, bar_count=1)
    return drift.build(lead, gs, tail, planes, bars=drift.SMALL[:1])


def direct(word, w, t):
    return max((sheet(word, w, t), layers(word)), key=lambda p: score(word, p))


def block(word, w, t):
    return max((vacancy.block(word, w, t), direct(word, w, t)), key=lambda p: score(word, p))


def fast(word):
    return vacancy.improve(word, vacancy.fast(word), direct, block)


def solve(word):
    """All lengths. See SHELLS.md for the worst-case cost of the exact fallback."""
    path = trio.solve(word)
    if not shells.passes(word, score(word, path)):
        return shells.exact(word)
    path = vacancy.improve(word, path)
    if not shells.passes(word, score(word, path), (2947, 4000)):
        return shells.exact(word)
    path = vacancy.improve(word, path, direct, block)
    if shells.passes(word, score(word, path), (737, 1000)):
        return path
    return shells.exact(word)


if __name__ == '__main__':
    import sys
    word = sys.argv[1]
    path = solve(word)
    print(score(word, path), path)
