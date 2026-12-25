"""Charge two consecutive blocked requests as a single repair. See DUET.md."""

from math import isqrt

import contract
import lift
import slide
from diagonal import D, F, MM, T
from fold import score, split
from scales import join

TWO, WALL = 10, 11


def masks(gs):
    out = []
    for parity, (bits, shifts) in enumerate(lift.masks(gs)):
        q = 1-2*parity
        two = bytearray(b and 0 <= i+q < len(gs) and bits[D][i+q]
                        and not (0 <= i+2*q < len(gs) and bits[D][i+2*q])
                        for i, b in enumerate(bits[F]))
        wall = bytearray(b and not bits[T][i] and not bits[F][i]
                         for i, b in enumerate(bits[MM]))
        out.append((bits+(two, wall), shifts))
    return out


def terms(w, t, n):
    yield from lift.terms(w, t, n)
    xs = slide.band(w, t)
    for y in (0, 1):
        u = 2*y-1
        for z in range(n):
            if 0 <= z-u < n:
                for x in xs:
                    if x-u in xs:
                        yield -5, (lift.bit(y, z, x, w, TWO), lift.bit(y, z-u, x, w, WALL))


def sheet(word, w, t):
    lead, gs, tail = split(word)
    m = len(gs)+1
    if w < 2*t+6 or t < 1 or m < 2*w:
        raise ValueError('Need t >= 1, w >= 2t+6 and at least 2w H sites')
    data = masks(gs)
    offsets = slide.choose(data, w, t, m//(2*w), terms, arity=5)
    return slide.build(lead, gs, tail, *lift.plan(gs, w, t, offsets, data))


def block(word, w, t):
    return max((contract.block(word, w, t), sheet(word, w, t)), key=lambda p: score(word, p))


def solve(word):
    best = contract.solve(word)
    indices = [i for i, c in enumerate(word) if c == 'H']
    if len(indices) >= 48:
        w = max(10, isqrt(len(indices)))
        best = max((best, sheet(word, w, w//5)), key=lambda p: score(word, p))
    a = (max(1, (len(indices)-1).bit_length())-1).bit_length()
    size = 512
    while size <= len(indices):
        w = size >> max(3, a//2)
        t = max(1, min(size >> a, w//4))
        if w >= 2*t+6:
            other = join(word, indices, size, lambda s: block(s, w, t))
            best = max((best, other), key=lambda p: score(word, p))
        size *= 2
    return best


if __name__ == '__main__':
    import sys
    word = sys.argv[1]
    path = solve(word)
    print(score(word, path), path)
