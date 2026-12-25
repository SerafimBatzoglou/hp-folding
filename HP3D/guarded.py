"""Recover sheet contacts when a third-row reservation prevents another move."""

from collections import defaultdict

import cascade
import exchange
import lift
import shells
import slide
import upstream
import vacancy
from diagonal import D, DD, F, M, MM
from endcap import FINAL_LONG
from fold import score, split
from overlap import passes
from streak import INNER, START
from upstream import CLEAR, LONG, SHORT, SINGLE, TARGET

BASE = TARGET+1
LEFT, RIGHT, INITIAL, INTERIOR, LATE, MATCHED = range(BASE, BASE+6)
# Source and target masks, optional third-row displacement in units of u and test.
RULES = (
    (START, INITIAL, None, None), (INNER, INTERIOR, None, None),
    (START, F, 0, M), (START, LEFT, 1, M), (START, RIGHT, -1, M),
    (INNER, exchange.ZERO, 1, M), (DD, exchange.GUARDED, 1, M),
    (FINAL_LONG, LONG, None, None), (FINAL_LONG, F, 0, M),
    (FINAL_LONG, LEFT, 1, M), (FINAL_LONG, RIGHT, -1, M),
    (FINAL_LONG, exchange.AFTER, 1, M),
    (SHORT, TARGET, 1, vacancy.FREE), (SHORT, LATE, 0, M),
    (SHORT, MATCHED, None, None), (SHORT, LEFT, 1, M), (SHORT, RIGHT, -1, M),
)
PRICE = {START: 3, INNER: 3, DD: 3, FINAL_LONG: 6, SHORT: 2}


def masks(gs):
    out = []
    for p, (bits, shifts) in enumerate(upstream.masks(gs)):
        assert len(bits) == BASE
        row = tuple(bytearray(len(gs)) for _ in range(6))
        left, right, initial, interior, late, matched = row
        for i, shift in enumerate(shifts):
            if shift:
                (left if shift == 1-2*p else right)[i+shift] = 1
                matched[i] = 1
            late[i] = bits[D][i] and not bits[F][i]
            initial[i] = bits[LONG][i] or bits[SINGLE][i]
            interior[i] = bits[LONG][i] or bits[MM][i]
        out.append((bits+row, shifts))
    return out


def events(w, t, n):
    for y in (0, 1):
        u = 2*y-1
        for z in range(2, n-2):
            for x in range(t+4, w-t-4):
                up = lift.bit(y, z+u, x, w, CLEAR)
                far = lift.bit(y, z+2*u, x, w, CLEAR)
                for a, b, delta, test in RULES:
                    event = (lift.bit(y, z, x, w, a), lift.bit(y, z-u, x, w, b), up, far)
                    if delta is not None:
                        event += (lift.bit(y, z-2*u, x+delta*u, w, test),)
                    yield (y, z, x), event


def terms(w, t, n):
    yield from cascade.terms(w, t, n)
    for _, factors in events(w, t, n):
        yield -PRICE[factors[0][1]], factors


def plan(gs, w, t, off, data, log=None):
    result = cascade.plan(gs, w, t, off, data)
    return apply(gs, w, t, off, data, result, log)


def apply(gs, w, t, off, data, result, log=None, skip=()):
    pts, (slots, _, pairs), special = result
    selected = defaultdict(dict)
    for (y, z, x), event in events(w, t, len(off)//2):
        if not all(data[a//2 % 2][0][k][j+off[a]] for a, k, j in event):
            continue
        a, kind, v = event[0]
        i = v+off[a]
        if i in skip:
            continue
        q = 1-2*(z % 2)
        start = min(i, i+q)
        if start not in pairs:
            start = min(i, i-q)
        assert start in pairs and i not in selected[start]
        selected[start][i] = kind
        if log is not None:
            log.append((y, z, x, kind, i, start))
    for start, hits in selected.items():
        _, y, z = pts[start+1]
        q = 1-2*(z % 2)
        i = start+int(q < 0)
        j = i+q
        extra = 3 if hits.get(j) == FINAL_LONG else 0
        assert sum(PRICE[k] for k in hits.values()) <= (2 if gs[j] == 1 else 6+extra)
        assert i not in special and j not in special
        left, mid, right = upstream.route(gs[i], gs[j], slots[i], slots[j], 2*y-1)
        pairs.remove(start)
        special[i] = left[::q]
        special[j] = right[::q]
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
    return max((upstream.block(word, w, t), sheet(word, w, t)),
               key=lambda path: score(word, path))


def fast(word):
    path = upstream.fast(word)
    if word.count('H') < 512 or passes(word, score(word, path), (3, 4)):
        return path
    return vacancy.improve(word, path, sheet, block)


def predictions(gs):
    h = len(gs)+1
    for j in range(9, h.bit_length()):
        size = 1 << j
        yield sum(core(gs[i:i+size-3]) for i in range(0, h-size+1, size))


def new_class(word):
    _, gs, _ = split(word)
    values = list(predictions(gs))
    return bool(values) and 10000*sum(values) >= (len(gs)+1)*len(values)


def covered(word):
    return new_class(word) or upstream.covered(word)


RATIO = (119, 160)


def solve(word):
    """All lengths. The bounded-H fallback may be expensive."""
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, RATIO):
        return path
    return shells.exact(word)
