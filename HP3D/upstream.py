"""Rehouse the H between long gaps on two unused rays above a sheet repair."""

from collections import Counter
from itertools import groupby
from math import isqrt

import cascade
import cross_slab
import directional
import lift
import shells
import slide
import streak
import vacancy
from diagonal import D, DL, F, M, MM
from fold import ladder, move, score, split
from overlap import passes

BASE = cascade.SHIFT+3*len(cascade.DEPTHS)
LONG, OTHER, SINGLE, CLEAR, SHORT, TARGET = range(BASE, BASE+6)
CASES = ((DL, LONG), (streak.INNER, OTHER), (streak.START, SINGLE),
         (SHORT, TARGET), (SHORT, LONG))


def masks(gs):
    out = []
    for parity, (bits, shifts) in enumerate(cascade.masks(gs)):
        assert len(bits) == BASE
        q = 1-2*parity
        long, other, single, clear, short, target = (bytearray(len(gs)) for _ in range(6))
        for i, gap in enumerate(gs):
            long[i] = gap >= 2 and not bits[F][i]
            other[i] = bits[MM][i] and not long[i]
            target[i] = gap == 1 and bits[vacancy.SAFE][i]
            single[i] = target[i] and bits[MM][i]
            short[i] = bits[D][i] and 0 <= i+q < len(gs) and gs[i+q] == 1
            clear[i] = 0 < i < len(gs)-1 and not any(bits[M][i-1:i+2])
        out.append((bits+(long, other, single, clear, short, target), shifts))
    return out


def events(w, t, n):
    band = slide.band(w, t)
    for y in (0, 1):
        u = 2*y-1
        for z in range(2, n-2):
            for x in band:
                if x-2 not in band or x+2 not in band:
                    continue
                up = lift.bit(y, z+u, x, w, CLEAR)
                far = lift.bit(y, z+2*u, x, w, CLEAR)
                for a, b in CASES:
                    test = (lift.bit(y, z, x, w, a), lift.bit(y, z-u, x, w, b), up, far)
                    if a == SHORT:
                        guard = (x+u, vacancy.FREE) if b == TARGET else (x, M)
                        test += (lift.bit(y, z-2*u, guard[0], w, guard[1]),)
                    yield (y, z, x), test


def terms(w, t, n):
    yield from cascade.terms(w, t, n)
    for _, factors in events(w, t, n):
        yield -2 if factors[0][1] == SHORT else -3, factors


def route(m, n, a, b, u):
    """Return the two P paths in scan order and the new site of the intervening H."""
    assert m >= 2 and n >= 1 and b == move(a, (-u, 0, 0))
    c = move(a, (0, 0, u))
    d = move(b, (0, 0, u))
    v = (0, u, 0)
    left = ladder(m, a, c, v)
    if n == 1:
        return left, d, [b]
    high = move(b, v)
    right = [high] if n == 2 else ladder(n-1, move(d, v), high, v)
    return left, d, right+[b]


def plan(gs, w, t, off, data, log=None):
    result = cascade.plan(gs, w, t, off, data)
    pts, (slots, spare, pairs), special = result
    selected = Counter()
    for (y, z, x), event in events(w, t, len(off)//2):
        if not all(data[a//2 % 2][0][k][i+off[a]] for a, k, i in event):
            continue
        a, kind, v = event[0]
        i = v+off[a]
        q = 1-2*(z % 2)
        start = min(i, i+q)
        if start not in pairs:
            start = min(i, i-q)
        assert start in pairs
        selected[start] += 2 if kind == SHORT else 3
        if log is not None:
            log.append((y, z, x, kind, i, start))
    for start, charge in selected.items():
        _, y, z = pts[start+1]
        q = 1-2*(z % 2)
        i = start+int(q < 0)
        j = i+q
        assert 0 < charge <= (2 if gs[j] == 1 else 6)
        assert i not in special and j not in special
        first, mid, second = route(gs[i], gs[j], slots[i], slots[j], 2*y-1)
        pairs.remove(start)
        special[i] = first[::q]
        special[j] = second[::q]
        pts[start+1] = mid
    return result


def sheet(word, w, t):
    head, gs, tail = split(word)
    n = (len(gs)+1)//(2*w) if w else 0
    if t < 1 or w < 2*t+6 or n < 1:
        raise ValueError('Need t >= 1, w >= 2t+6 and at least 2w H sites')
    data = masks(gs)
    off = slide.choose(data, w, t, n, terms, arity=5)
    return slide.build(head, gs, tail, *plan(gs, w, t, off, data))


def core(gs):
    h = len(gs)+1
    counts = [[sum(row) for row in flags] for flags, _ in masks(gs)]
    g = sum(k > 0 for k in gs)
    ell = sum(k >= 2 for k in gs)
    r = sum(k > 0 and not (i and gs[i-1]) for i, k in enumerate(gs))
    return cascade.margin(counts, h, g, r, ell, terms)


def block(word, w, t):
    return max((cross_slab.block(word, w, t), sheet(word, w, t)),
               key=lambda path: score(word, path))


def fast(word):
    h = word.count('H')
    if h >= 512 and separated(split(word)[1]):
        # Try a nearly square sheet before the more expensive portfolio.
        quick = sheet(word, 7*isqrt(h)//8, 1)
        if passes(word, score(word, quick), (3, 4)):
            return quick
    else:
        quick = None
    path = directional.fast(word)
    if quick is not None:
        path = max((quick, path), key=lambda p: score(word, p))
    if h < 512 or passes(word, score(word, path), (3, 4)):
        return path
    return vacancy.improve(word, path, sheet, block)


def predictions(gs):
    h = len(gs)+1
    for j in range(9, h.bit_length()):
        size = 1 << j
        yield sum(core(gs[i:i+size-3]) for i in range(0, h-size+1, size))


def separated(gs):
    """Concatenations of 1 2^d 1 0^z, d >= 5 and 3d <= z <= 39d/10."""
    runs = [(v, sum(1 for _ in a)) for v, a in groupby(min(k, 2) for k in gs)]
    if not runs or len(runs) % 4:
        return False
    for i in range(0, len(runs), 4):
        first, (kind, d), last, (zero, z) = runs[i:i+4]
        if first != (1, 1) or last != first or kind != 2 or zero or d < 5:
            return False
        if z < 3*d or 10*z > 39*d:
            return False
    return True


def new_class(word):
    _, gs, _ = split(word)
    if separated(gs):
        return True
    values = list(predictions(gs))
    return bool(values) and 10000*sum(values) >= (len(gs)+1)*len(values)


def covered(word):
    return new_class(word) or directional.covered(word)


RATIO = (743, 1000)


def solve(word):
    """All lengths. Exact search on bounded H counts can be expensive."""
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, RATIO):
        return path
    return shells.exact(word)
