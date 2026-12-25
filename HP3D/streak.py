"""Count a shared deletion edge even when neither pairing phase is known."""

import lift
import shells
import slide
import span
import trio
import vacancy
from diagonal import D, DD, F, MM
from fold import score, split

INNER, START = 27, 28


def masks(gs):
    data = []
    for p, (bits, shifts) in enumerate(vacancy.masks(gs)):
        q = 1-2*p
        inner = bytearray(a and 0 <= i-q < len(gs) and bits[D][i-q]
                          for i, a in enumerate(bits[DD]))
        start = bytearray(a and bits[F][i] for i, a in enumerate(bits[DD]))
        data.append((bits+(inner, start), shifts))
    return data


def terms(w, t, n):
    yield from span.terms(w, t, n)
    band = slide.band(w, t)
    for y in (0, 1):
        u = 2*y-1
        for z in range(n):
            for x in band:
                if x-u not in band or x+u not in band:
                    continue
                a = lift.bit(y, z, x, w, INNER)
                for middle, far in ((INNER, MM), (START, vacancy.SAFE)):
                    if 0 <= z-2*u < n:
                        yield -1, (a, lift.bit(y, z-u, x, w, middle),
                                   lift.bit(y, z-2*u, x, w, far))
                    if y == 0 and 0 < z < n-1:
                        yield -1, (a, lift.bit(y, z+1, x, w, MM),
                                   lift.bit(1, z, x, w, middle), lift.bit(1, z-1, x, w, far))


def sheet(word, w, t):
    lead, gs, tail = split(word)
    if w < 2*t+6 or t < 1 or len(gs)+1 < 2*w:
        raise ValueError('Need t >= 1, w >= 2t+6 and at least 2w H sites')
    data = masks(gs)
    off = slide.choose(data, w, t, (len(gs)+1)//(2*w), terms, arity=5)
    return slide.build(lead, gs, tail, *vacancy.plan(gs, w, t, off, data))


def block(word, w, t):
    return max((span.block(word, w, t), sheet(word, w, t)), key=lambda p: score(word, p))


def fast(word):
    return vacancy.improve(word, span.fast(word), sheet, block)


def solve(word):
    """Preserve the earlier score guards and their bounded-H exact returns."""
    path = trio.solve(word)
    if not shells.passes(word, score(word, path)):
        return shells.exact(word)
    for direct, local, ratio in ((vacancy.sheet, vacancy.block, (2947, 4000)),
                                 (span.direct, span.block, (737, 1000)),
                                 (sheet, block, (1843, 2500))):
        path = vacancy.improve(word, path, direct, local)
        if not shells.passes(word, score(word, path), ratio):
            return shells.exact(word)
    return path


if __name__ == '__main__':
    import sys
    word = sys.argv[1]
    path = solve(word)
    print(score(word, path), path)
