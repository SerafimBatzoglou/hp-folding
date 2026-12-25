"""Cancel the first request of a streak and recover diagonal edges. See DIAGONAL.md."""

import mirror
import shortcut
import slide
from fold import score, split

D, M, DD, MM, DL, F, SINGLE, T, BLOCK = range(9)


def masks(gs):
    out = []
    for bits, shifts in shortcut.masks(gs):
        blocked = bytearray(a and not b for a, b in zip(bits[M], bits[T]))
        out.append((bits+(blocked,), shifts))
    return out


def terms(w, t, N):
    """Twice the cost. A factor is identified by row, mask and unshifted index."""
    xs = slide.band(w, t)

    def bit(y, z, X, k):
        return slide.row(y, z), k, slide.index(y, z, X, w)

    for y in (0, 1):
        u = 2*y-1
        for z in range(N):
            j = z-u
            if not 0 <= j < N:
                continue
            for X in xs:
                a = bit(y, z, X, F)
                b = bit(y, z, X, SINGLE)
                target = bit(y, j, X, M)
                fresh = bit(y, j, X, T)
                yield 14, (bit(y, z, X, D), target)
                yield 4, (bit(y, z, X, DL), target)
                if X-u in xs:
                    yield -9, (bit(y, z, X, DD), bit(y, j, X, MM))
                yield -9, (a, fresh)
                yield -5, (b, fresh)
                if 0 <= j-u < N:
                    c = bit(y, j-u, X, BLOCK)
                    yield -2, (a, bit(y, j, X, F), c)
                    yield -2, (b, bit(y, j, X, SINGLE), c)
                    if X+u in xs:
                        yield -2, (b, bit(y, j, X+u, F), bit(y, j-u, X+u, BLOCK))
                if not y:
                    for Y, l in ((X, z), (X-1, z), (X, z-1)):
                        if Y in xs and l >= 1:
                            yield -2, (a, bit(y, j, X, BLOCK), bit(1, l, Y, F),
                                       bit(1, l-1, Y, BLOCK))


def plan(gs, w, t, offsets, data):
    pts = slide.stations(len(gs)+1, w, offsets)
    bypassed = {}
    for (a, _, ia), (b, _, ib) in shortcut.trials(w, t, len(offsets)//2):
        i, j = ia+offsets[a], ib+offsets[b]
        p = a//2 % 2
        if data[p][0][F][i] and data[1-p][0][T][j]:
            bypassed[i] = 1-2*p
    # Cancel before pairing so the surviving tail of a streak is paired afresh.
    base = slide.assign(gs, pts, data, bypassed)
    slots, spare, pairs = base
    assert not (spare.keys() & bypassed.keys())
    routes = {i: shortcut.cross(gs[i], slots[i], q) for i, q in bypassed.items()}
    return pts, base, routes


def diagonal(word, w, t):
    lead, gs, tail = split(word)
    m = len(gs)+1
    if w < 2*t+6 or t < 1 or m < 2*w:
        raise ValueError('Need t >= 1, w >= 2t+6 and at least 2w H sites')
    data = masks(gs)
    offsets = slide.choose(data, w, t, m//(2*w), terms)
    return slide.build(lead, gs, tail, *plan(gs, w, t, offsets, data))


def solve(word):
    return shortcut.extend(word, mirror.solve(word), diagonal)


if __name__ == '__main__':
    import sys
    word = sys.argv[1]
    path = solve(word)
    print(score(word, path), path)
