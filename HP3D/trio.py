"""Discount the last two requests of a triple after a lift or bypass."""

from math import isqrt

import duet
import lift
import shelf
import slide
from diagonal import D, F, M, T
from fold import score, split
from scales import join

THREE, BLOCK, SHORT = 12, 13, 14


def masks(gs):
    out = []
    for parity, (bits, shifts) in enumerate(duet.masks(gs)):
        q = 1-2*parity
        three, block, short = (bytearray(len(gs)) for _ in range(3))
        for i, start in enumerate(bits[F]):
            if bits[T][i] and 0 <= i+2*q < len(gs):
                short[i] = bits[M][i+q] and bits[M][i+2*q]
            if start and 0 <= i+2*q < len(gs):
                block[i] = bits[M][i+q] and bits[M][i+2*q]
                three[i] = (bits[D][i+q] and bits[D][i+2*q] and
                            not (0 <= i+3*q < len(gs) and bits[D][i+3*q]))
        out.append((bits+(three, block, short), shifts))
    return out


def terms(w, t, n):
    yield from duet.terms(w, t, n)
    band = slide.band(w, t)
    for (y, z, x), (_, _, free) in lift.trials(w, t, n):
        u = 2*y-1
        if x-2*u in band:
            source = lift.bit(y, z, x, w, THREE)
            yield -5, (source, lift.bit(y, z-u, x, w, BLOCK), free)
            yield -5, (source, lift.bit(y, z-u, x, w, SHORT))


def sheet(word, w, t):
    lead, gs, tail = split(word)
    if w < 2*t+6 or t < 1 or len(gs)+1 < 2*w:
        raise ValueError('Need t >= 1, w >= 2t+6 and at least 2w H sites')
    data = masks(gs)
    off = slide.choose(data, w, t, (len(gs)+1)//(2*w), terms, arity=5)
    return slide.build(lead, gs, tail, *lift.plan(gs, w, t, off, data))


def block(word, w, t):
    return max((shelf.block(word, w, t), sheet(word, w, t)), key=lambda p: score(word, p))


def solve(word):
    best = shelf.solve(word)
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
