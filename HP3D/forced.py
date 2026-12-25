"""Score edges with one or two forced repairs. See FORCED.md."""

import lift
import remnant
import shells
import slide
import span
import streak
import vacancy
import variable
from diagonal import D, F, M, MM, T
from fold import score, split
from streak import INNER, START
from trio import THREE

LATER, THIRD, SECOND, UNION, MORE, TAIL3, TAIL5 = range(29, 36)
# Three disjoint row tests. A and B always supply a noninitial deletion.
ANCHOR = (LATER, T)
DOUBLE = (INNER, MORE)
FIRST = (F, vacancy.SAFE)


def masks(gs):
    data = []
    for p, (bits, shifts) in enumerate(streak.masks(gs)):
        step = 1-2*p
        later = bytearray(b and not a for b, a in zip(bits[D], bits[F]))
        third = bytearray(a and later[i-step] for i, a in enumerate(later))
        second = bytearray(a-b for a, b in zip(later, third))
        either = bytearray(a or b for a, b in zip(bits[MM], bits[T]))
        more = bytearray(a and not b for a, b in zip(bits[MM], bits[T]))
        tails = tuple(bytearray(0 <= i+(m-1)*step < len(gs)
                                and not bits[M][i+(m-3)*step]
                                and bits[MM][i+(m-2)*step] for i in range(len(gs)))
                      for m in (3, 5))
        data.append((bits+(later, third, second, either, more)+tails, shifts))
    return data


def terms(w, t, n):
    yield from span.terms(w, t, n)
    xs = slide.band(w, t)
    for x in xs:
        for y in (0, 1):
            u = 2*y-1
            for z in range(2, n-2):
                for j, start, target in ((3, THREE, TAIL3), (5, vacancy.FIVE, TAIL5)):
                    if x-(j-1)*u in xs:
                        yield -5, (lift.bit(y, z, x, w, start), lift.bit(y, z-u, x, w, target))
        if x-1 not in xs or x+1 not in xs:
            continue

        def site(y, z, k):
            return lift.bit(y, z, x, w, k)

        def test(y, z, pair):
            i, j = pair
            return site(y, z, i), site(y, z+1-2*y, j)

        for z in range(n):
            for y in (0, 1):
                u = 2*y-1
                if 0 <= z-2*u < n:
                    for pair in ((INNER, UNION), (START, vacancy.SAFE)):
                        yield -1, (site(y, z, INNER),)+test(y, z-u, pair)
                    for pair in ((THIRD, M), (SECOND, T)):
                        yield -2, (site(y, z, F),)+test(y, z-u, pair)
            if 0 < z < n-1:
                for a in (ANCHOR, DOUBLE, FIRST):
                    for b in (ANCHOR, DOUBLE, FIRST):
                        if (a, b) != (FIRST, FIRST):
                            yield (-1 if a == DOUBLE else -2), test(0, z, a)+test(1, z, b)
            if 2 <= z < n-1:
                for a, b in ((ANCHOR, ANCHOR), (FIRST, ANCHOR), (ANCHOR, FIRST)):
                    yield -2, test(0, z, a)+test(1, z-1, b)


def sheet(word, w, t):
    lead, gs, tail = split(word)
    if w < 2*t+6 or t < 1 or len(gs)+1 < 2*w:
        raise ValueError('Need t >= 1, w >= 2t+6 and at least 2w H sites')
    data = masks(gs)
    off = slide.choose(data, w, t, (len(gs)+1)//(2*w), terms, arity=5)
    return slide.build(lead, gs, tail, *vacancy.plan(gs, w, t, off, data))


def block(word, w, t):
    best = max((streak.block(word, w, t), variable.direct(word), sheet(word, w, t)),
               key=lambda p: score(word, p))
    return remnant.improve(word, best, local=True)


def fast(word):
    return vacancy.improve(word, remnant.fast(word), sheet, block)


def solve(word):
    path = vacancy.improve(word, remnant.solve(word), sheet, block)
    if not shells.passes(word, score(word, path), (3687, 5000)):
        return shells.exact(word)
    return path


if __name__ == '__main__':
    import sys
    word = sys.argv[1]
    path = solve(word)
    print(score(word, path), path)
