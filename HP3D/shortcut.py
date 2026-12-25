"""Use the space above a single P to connect two diagonal slot rays."""

from math import isqrt

import borrow
import slide
from fold import move, score, split
from scales import join


def masks(gs):
    data = []
    for p, (bits, shifts) in enumerate(slide.masks(gs)):
        q = 1-2*p
        fresh = bytearray(g == 1 and (not 0 <= i-q < len(gs) or not bits[1][i-q])
                          for i, g in enumerate(gs))
        data.append((bits+(fresh,), shifts))
    return data


def trials(w, t, N):
    for y in (0, 1):
        for z in range(N):
            j = z+1-2*y
            if not 0 <= j < N:
                continue
            for X in slide.band(w, t):
                yield ((slide.row(y, z), 6, slide.index(y, z, X, w)),
                       (slide.row(y, j), 7, slide.index(y, j, X, w)))


def terms(w, t, N):
    yield from slide.terms(w, t, N)
    for pair in trials(w, t, N):
        yield -6, pair


def cross(n, a, q):
    """Go out on the spare first in forward repair order."""
    X, Y, z = a
    u = 1 if Y == 2 else -1
    c = (X, Y, z-u)
    b = (X+u, Y, z-u)
    k = n//2
    v = (0, u, 0)
    middle = [move(c, v, k)] if n % 2 else []
    path = [move(b, v, j) for j in range(k)]+middle+[move(a, v, j) for j in reversed(range(k))]
    return path[::q]


def plan(gs, w, t, offsets, data):
    pts = slide.stations(len(gs)+1, w, offsets)
    base = slide.assign(gs, pts, data)
    slots, spare, pairs = base
    routes = {}
    for (a, _, ia), (b, _, ib) in trials(w, t, len(offsets)//2):
        i, j = ia+offsets[a], ib+offsets[b]
        z = a//2
        if data[z % 2][0][6][i] and data[1-z % 2][0][7][j]:
            q = 1-2*(z % 2)
            pairs.remove(min(i, i+q))
            assert i not in spare and gs[i+q] == gs[j] == 1
            routes[i] = cross(gs[i], slots[i], q)
    return pts, base, routes


def shortcut(word, w, t):
    lead, gs, tail = split(word)
    m = len(gs)+1
    if w < 2*t+6 or t < 1 or m < 2*w:
        raise ValueError('Need t >= 1, w >= 2t+6 and at least 2w H sites')
    data = masks(gs)
    offsets = slide.choose(data, w, t, m//(2*w), terms)
    return slide.build(lead, gs, tail, *plan(gs, w, t, offsets, data))


def extend(word, best, sheet):
    """Add a sheet, including competition with the core menu at every scale."""
    indices = [i for i, x in enumerate(word) if x == 'H']
    if len(indices) >= 48:
        w = max(10, isqrt(len(indices)))
        best = max((best, sheet(word, w, w//5)), key=lambda p: score(word, p))
    K = max(1, (len(indices)-1).bit_length())
    a = (K-1).bit_length()
    B = 128
    while B <= len(indices):
        w = B >> max(3, a//2)
        t = max(1, min(B >> a, w//4))
        if w >= 2*t+6:
            def block(s):
                return max((borrow.block(s), sheet(s, w, t)), key=lambda p: score(s, p))
            other = join(word, indices, B, block)
            best = max((best, other), key=lambda p: score(word, p))
        B *= 2
    return best


def solve(word):
    return extend(word, slide.solve(word), shortcut)


if __name__ == '__main__':
    import sys
    word = sys.argv[1]
    path = solve(word)
    print(score(word, path), path)
