"""Reassign an occupied HH slot by routing its owner transversely."""

from math import isqrt

import duet
import lift
import slide
from diagonal import D, F, M
from fold import score, split
from scales import join

BEFORE, AFTER, EMPTY = 10, 11, 12


def masks(gs):
    out = []
    for parity, (bits, shifts) in enumerate(lift.masks(gs)):
        q = 1-2*parity
        left, right = bytearray(len(gs)), bytearray(len(gs))
        for j, shift in enumerate(shifts):
            if shift and not (0 <= j+q < len(gs) and bits[D][j+q]):
                mark = left if shift == q else right
                mark[j+shift] = 1
        empty = bytearray(not b for b in bits[M])
        out.append((bits+(left, right, empty), shifts))
    return out


def trials(w, t, n):
    for y in (0, 1):
        u = 2*y-1
        for z in range(2, n-2):
            for x in slide.band(w, t):
                for flag, owner in ((BEFORE, x+u), (AFTER, x-u)):
                    yield (y, z, x), (lift.bit(y, z, x, w, F), lift.bit(y, z-u, x, w, flag),
                                      lift.bit(y, z-2*u, owner, w, EMPTY))


def terms(w, t, n):
    yield from lift.terms(w, t, n)
    yield from lift.change_terms(w, trials(w, t, n))


def plan(gs, w, t, offsets, data):
    changes = {}
    for (_, z, _), event in trials(w, t, len(offsets)//2):
        if all(data[a//2 % 2][0][k][i+offsets[a]] for a, k, i in event):
            i, zero, far = [j+offsets[a] for a, _, j in event]
            q = (-1)**z
            owner = zero+(q if event[1][1] == BEFORE else -q)
            assert i not in changes
            changes[i] = zero, owner, far
    result = lift.plan(gs, w, t, offsets, data, changes)
    pts, (slots, spare, _), special = result
    for i, (zero, owner, far) in changes.items():
        assert i not in spare and i not in special and owner not in special
        assert spare[owner][0] == slots[zero] and gs[zero] == 0
        spare[i] = slots[zero], bool(pts[i][2] % 2)
        spare[owner] = slots[far], bool(pts[owner][2] % 2)
    return result


def sheet(word, w, t):
    lead, gs, tail = split(word)
    m = len(gs)+1
    if w < 2*t+6 or t < 1 or m < 2*w:
        raise ValueError('Need t >= 1, w >= 2t+6 and at least 2w H sites')
    data = masks(gs)
    offsets = slide.choose(data, w, t, m//(2*w), terms, arity=5)
    return slide.build(lead, gs, tail, *plan(gs, w, t, offsets, data))


def block(word, w, t):
    return max((duet.block(word, w, t), sheet(word, w, t)), key=lambda p: score(word, p))


def solve(word):
    best = duet.solve(word)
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
