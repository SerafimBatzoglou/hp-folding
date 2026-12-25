
"""Free a blocked entrance by lifting both rays of the next long gap. See LIFT.md."""
from math import isqrt

import arches
import diagonal
import ports
import shortcut
import slide
from diagonal import F, M, SINGLE, T
from fold import ladder, move, score, split
from scales import join

FREE = 9


def masks(gs):
    out = []
    for p, (bits, shifts) in enumerate(diagonal.masks(gs)):
        q = 1-2*p
        busy = bits[M]
        pair = bytearray(not b and 0 <= i-q < len(gs) and not busy[i-q]
                         for i, b in enumerate(busy))
        out.append((bits+(pair,), shifts))
    return out


def bit(y, z, X, w, index):
    return slide.row(y, z), index, slide.index(y, z, X, w)


def trials(w, t, N):
    for y in (0, 1):
        u = 2*y-1
        for z in range(2, N-2):
            for X in slide.band(w, t):
                yield (y, z, X), (bit(y, z, X, w, F), bit(y, z-u, X, w, F),
                                  bit(y, z-2*u, X, w, FREE))


def terms(w, t, N):
    """Twice the original loss plus the change and upper bounds for lost credits."""
    yield from diagonal.terms(w, t, N)
    yield from change_terms(w, trials(w, t, N))


def change_terms(w, events):
    for (y, z, X), event in events:
        u = 2*y-1
        single = (bit(y, z, X, w, SINGLE),)+event[1:]
        yield -9, event
        yield -5, single
        upstream = bit(y, z+u, X, w, F)
        yield 2, event+(upstream,)
        yield 2, single+(upstream,)
        yield 2, event+(bit(y, z+u, X-u, w, F),)
        for a, b in ((X, z), (X+u, z), (X, z+u)):
            yield 2, event+(bit(1-y, b, a, w, F), bit(1-y, b+u, a, w, M))


def plan(gs, w, t, offsets, data, additional=()):
    pts = slide.stations(len(gs)+1, w, offsets)
    skip, lifts = {}, {}
    n = len(offsets)//2
    for (a, _, ia), (b, _, ib) in shortcut.trials(w, t, n):
        i, j = ia+offsets[a], ib+offsets[b]
        p = a//2 % 2
        if data[p][0][F][i] and data[1-p][0][T][j]:
            skip[i] = 1-2*p
    for (y, z, X), event in trials(w, t, n):
        if all(data[a//2 % 2][0][k][i+offsets[a]] for a, k, i in event):
            i, j, _ = [h+offsets[a] for a, _, h in event]
            assert i not in skip and j not in lifts
            lifts[j] = i
    base = slide.assign(gs, pts, data, skip.keys() | set(lifts.values()) | set(additional))
    slots, spare, pairs = base
    special = {i: shortcut.cross(gs[i], slots[i], q) for i, q in skip.items()}
    for j, i in lifts.items():
        y, z = pts[i][1:]
        u = 2*y-1
        assert i not in spare and j in spare and j not in special
        spare[i] = slots[j], bool(z % 2)
        del spare[j]
        side = (0, u, -u)
        a, b = move(pts[j], side), move(pts[j+1], side)
        special[j] = ladder(gs[j], a, b, (0, u, 0))
    return pts, base, special


def sheet(word, w, t):
    lead, gs, tail = split(word)
    m = len(gs)+1
    if w < 2*t+6 or t < 1 or m < 2*w:
        raise ValueError('Need t >= 1, w >= 2t+6 and at least 2w H sites')
    data = masks(gs)
    offsets = slide.choose(data, w, t, m//(2*w), terms, arity=5)
    return slide.build(lead, gs, tail, *plan(gs, w, t, offsets, data))


def block(word, w, t):
    return max((ports.block(word, w, t), sheet(word, w, t)), key=lambda p: score(word, p))


def solve(word):
    best = arches.solve(word)
    indices = [i for i, c in enumerate(word) if c == 'H']
    if len(indices) >= 48:
        w = max(10, isqrt(len(indices)))
        direct = sheet(word, w, w//5)
        best = max((best, direct), key=lambda p: score(word, p))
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
