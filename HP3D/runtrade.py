"""Use runs of three and four with the exchange sheet. See RUNTRADE.md."""

import exchange
import lift
import shells
import slide
import streak
import trio
import vacancy
from diagonal import M
from fold import score, split

FOUR_TARGETS = 45


def masks(gs):
    result = []
    for parity, (bits, shifts) in enumerate(exchange.masks(gs)):
        step = 1-2*parity
        window = bytearray(len(gs))
        for i, good in enumerate(bits[vacancy.SAFE]):
            if good and 0 <= i+3*step < len(gs):
                window[i] = (bits[M][i+step] and bits[M][i+2*step]
                             and bits[vacancy.SAFE][i+3*step])
        result.append((bits+(window,), shifts))
    return result


def terms(w, t, n):
    yield from exchange.terms(w, t, n)
    xs = slide.band(w, t)
    for (y, z, x), (_, _, free) in lift.trials(w, t, n):
        step = 1-2*y
        if x+2*step in xs:
            yield -5, (lift.bit(y, z, x, w, trio.THREE),
                       lift.bit(y, z+step, x, w, streak.START), free)
        if x+3*step in xs:
            yield -5, (lift.bit(y, z, x, w, vacancy.FOUR),
                       lift.bit(y, z+step, x, w, FOUR_TARGETS))


def sheet(word, w, t):
    head, gs, tail = split(word)
    if w < 2*t+6 or t < 1 or len(gs)+1 < 2*w:
        raise ValueError('Need t >= 1, w >= 2t+6 and at least 2w H sites')
    data = masks(gs)
    off = slide.choose(data, w, t, (len(gs)+1)//(2*w), terms, arity=5)
    return slide.build(head, gs, tail, *exchange.plan(gs, w, t, off, data))


def block(word, w, t):
    return max((exchange.block(word, w, t), sheet(word, w, t)), key=lambda p: score(word, p))


def fast(word):
    return vacancy.improve(word, exchange.fast(word), sheet, block)


def solve(word):
    """All lengths, with the bounded-H exact fallback of SHELLS.md."""
    path = vacancy.improve(word, exchange.solve(word), sheet, block)
    if not shells.passes(word, score(word, path), (2953, 4000)):
        return shells.exact(word)
    return path


if __name__ == '__main__':
    import sys
    word = sys.argv[1]
    path = solve(word)
    print(score(word, path), path)
