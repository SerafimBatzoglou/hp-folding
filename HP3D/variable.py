"""A direct linear-time fold between runs of long P gaps. See VARIABLE.md."""

from math import isqrt

import drift
import streak
from fold import score, split


def counts(word):
    _, gs, _ = split(word)
    long = [m >= 2 for m in gs]
    g = sum(bool(m) for m in gs)
    r = sum(m > 0 and (not i or not gs[i-1]) for i, m in enumerate(gs))
    j = sum(b and (not i or not long[i-1]) for i, b in enumerate(long))
    return word.count('H'), g, r, sum(long), j


def numerator(h, g, l, j, w):
    """The lower bound for width w in units of 1/(6w) contact."""
    cost = (5*w-17)*6*w+12*(5*w-15)
    return 16*w*h+6*w*(g-18)+(5*w-15)*(h-l)-cost*(j+1)


def width(h, l, j):
    a = max(4, isqrt(max(0, (h-l)//(2*(j+1))-6)))
    b = a+1
    return a if b*numerator(h, 0, l, j, a) >= a*numerator(h, 0, l, j, b) else b


def lower(h, g, l, j):
    w = width(h, l, j)
    return max(0, -(-numerator(h, g, l, j, w)//(6*w)))


def sufficient(h, g, r, l, j):
    """True certifies three quarters for the direct fold."""
    return 4*lower(h, g, l, j) >= 3*((20*h-8-2*g-3*(r+l))//4)


def planes(gs, w):
    if w < 4:
        raise ValueError('Need width at least four')
    stop = len(gs)+1
    lengths = [0]*(stop+1)
    lengths[-2] = 1
    for i in reversed(range(len(gs))):
        if gs[i] <= 1:
            lengths[i] = 1+lengths[i+1]
    i = x = z = 0
    previous = 3
    while i < stop:
        size = max(3, min(w, lengths[i]//2))
        if previous == 3 and size > 3 and z:
            x -= 1
        sites = drift.bar(0) if size == 3 else drift.rectangle(size, 2)
        if z % 2:
            sites.reverse()
        yield int(size > 3), [(a+x, y, z) for a, y in sites[:stop-i]]
        i += 2*size
        previous = size
        z += 1


def direct(word, w=None):
    lead, gs, tail = split(word)
    if lead == len(word):
        return [(0, 0, i) for i in range(lead)]
    if w is None:
        h, _, _, l, j = counts(word)
        w = width(h, l, j)
    return drift.build(lead, gs, tail, planes(gs, w), bars=drift.SMALL[:1])


def fast(word):
    return max((streak.fast(word), direct(word)), key=lambda p: score(word, p))


def solve(word):
    return max((streak.solve(word), direct(word)), key=lambda p: score(word, p))


if __name__ == '__main__':
    import sys
    word = sys.argv[1]
    path = direct(word)
    print(score(word, path), path)
