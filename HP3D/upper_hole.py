"""Use an empty H station one level above the single after a terminal request."""

from itertools import groupby

import cascade
import duet
import guarded
import lift
import runtrade
import shells
import slide
import trio
import vacancy
from fold import score, split
from overlap import passes

NOT_SHORT = guarded.MATCHED+1
LIMITS = ((3, 7, 25, 52), (3, 8, 28, 56), (4, 7, 26, 58), (4, 8, 29, 61))
RUN = {duet.TWO: 2, trio.THREE: 3, vacancy.FOUR: 4}
# The first three terms are anchored at the first D. The two isolated-pair
# terms are anchored at the second. Each added mask requires a single next.
LENGTHS = {**RUN, cascade.PAIR: 1, cascade.PAIR+2: 1}
END = {k: NOT_SHORT+j for j, k in enumerate(LENGTHS, 1)}


def masks(gs):
    result = []
    for parity, (bits, shifts) in enumerate(guarded.masks(gs)):
        assert len(bits) == NOT_SHORT
        q = 1-2*parity
        other = bytearray(not b for b in bits[guarded.SHORT])
        ends = tuple(bytearray(b and 0 <= i+q*n < len(gs) and gs[i+q*n] == 1
                               for i, b in enumerate(bits[mask]))
                     for mask, n in LENGTHS.items())
        result.append((bits+(other,)+ends, shifts))
    return result


def events(w, t, n):
    for (y, z, x), _ in lift.trials(w, t, n):
        u = 2*y-1
        if x-u not in slide.band(w, t):
            continue
        yield (y, z, x), (lift.bit(y, z, x, w, guarded.SHORT),
                          lift.bit(y, z-u, x, w, vacancy.SAFE),
                          lift.bit(y, z+u, x-u, w, vacancy.LONG),
                          lift.bit(y, z+2*u, x-u, w, NOT_SHORT))


def terms(w, t, n):
    yield from basic_terms(w, t, n)
    for (y, z, x, depth), event in cascade.events(w, t, n):
        yield -5, event
        row, mask, k = event[0]
        if not depth:
            if mask not in END or event[1][1] not in (cascade.TARGET+1, cascade.TARGET+6):
                continue
            event = ((row, END[mask], k), *event[1:])
        u = 2*y-1
        yield 5, (*event, lift.bit(y, z+u, x-u, w, vacancy.LONG),
                  lift.bit(y, z+2*u, x-u, w, NOT_SHORT))


def basic_terms(w, t, n):
    """The upper vacancy and guarded rules on RUNTRADE alone."""
    for _, event in events(w, t, n):
        yield -5, event
    for _, event in guarded.events(w, t, n):
        yield -guarded.PRICE[event[0][1]], event
    for price, factors in runtrade.terms(w, t, n):
        yield price, factors
        row, mask, k = factors[0]
        if price != -5 or mask not in RUN:
            continue
        z = row//2
        y = (row % 2) ^ (z % 2)
        u = 2*y-1
        x = (2*w*(z+1)-1-y-k if row % 2 else k+1-y-2*w*z)-RUN[mask]*u
        if x in slide.band(w, t):
            yield 5, ((row, END[mask], k), *factors[1:],
                      lift.bit(y, z+u, x, w, vacancy.LONG),
                      lift.bit(y, z+2*u, x, w, NOT_SHORT))


def plan(gs, w, t, off, data, log=None):
    result = guarded.plan(gs, w, t, off, data)
    return apply(gs, w, t, off, data, result, log)


def apply(gs, w, t, off, data, result, log=None):
    pts, (slots, spare, pairs), special = result
    for (y, z, x), event in events(w, t, len(off)//2):
        if not all(data[a//2 % 2][0][k][j+off[a]] for a, k, j in event):
            continue
        row, _, v = event[0]
        i = v+off[row]
        q, u = 1-2*(z % 2), 2*y-1
        start = min(i, i+q)
        if log is not None:
            log.append((i, (x-u, y, z+u), start in pairs))
        if start in pairs:
            assert i not in spare and i not in special and i+q not in special
            pairs.remove(start)
            spare[i] = slots[i+q], q < 0
            special[i+q] = [(x-u, y, z+u)]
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
    return max((guarded.block(word, w, t), sheet(word, w, t)),
               key=lambda path: score(word, path))


def fast(word):
    path = guarded.fast(word)
    if word.count('H') < 512 or passes(word, score(word, path), (3, 4)):
        return path
    return vacancy.improve(word, path, sheet, block)


def predictions(gs):
    h = len(gs)+1
    for j in range(9, h.bit_length()):
        size = 1 << j
        yield sum(core(gs[i:i+size-3]) for i in range(0, h-size+1, size))


def mixed(gs):
    """Each unit has two runs of long gaps separated and flanked by singles."""
    runs = [(v, sum(1 for _ in a)) for v, a in groupby(min(k, 2) for k in gs)]
    if not runs or len(runs) % 6:
        return False
    for j in range(0, len(runs), 6):
        body, (kind, z) = runs[j:j+5], runs[j+5]
        if body[0] == (1, 2):
            body.reverse()
        if kind or not any(lo <= z <= hi and body == [(1, 1), (2, a), (1, 1), (2, b), (1, 2)]
                           for a, b, lo, hi in LIMITS):
            return False
    return True


def new_class(word):
    _, gs, _ = split(word)
    if mixed(gs):
        return True
    values = list(predictions(gs))
    return bool(values) and 10000*sum(values) >= (len(gs)+1)*len(values)


def covered(word):
    return new_class(word) or guarded.covered(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, guarded.RATIO):
        return path
    return shells.exact(word)
