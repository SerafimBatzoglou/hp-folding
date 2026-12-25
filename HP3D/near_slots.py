"""Fit the side repair to its possible starts and move a blocking P into the hole."""

from collections import defaultdict
from itertools import chain, product

import cascade
import dense_centers as old
from dense_centers import RATIO, passes, upper
import flag_cycles
from fold import score, split
import guarded
import lift
import shells
import slide
import upstream
import vacancy
from diagonal import D, F, M


BOXES = (
    (320, 600, 0, 100, 212),
    (350, 650, 15, 95, 218),
    (400, 600, 0, 100, 222),
    (400, 600, 25, 100, 233),
    (400, 600, 30, 100, 238),
    (450, 600, 35, 100, 243),
    (480, 560, 45, 100, 249),
    (500, 540, 45, 100, 250),
    (490, 540, 45, 95, 250),
    (340, 430, 40, 80, 231),
    (350, 430, 40, 80, 233),
    (350, 440, 40, 70, 235),
    (350, 400, 45, 75, 236),
)


# Start with GUARDED masks. Pairs of bits for the upper two rows,
# then six source masks, then the disjoint target classes per source.
BASE = guarded.BASE+6
KINDS = tuple(product('DAW', (False, True)))
NEAR, FAR = BASE, BASE+2
SOURCE = BASE+4
TARGET = SOURCE+len(KINDS)


def cases():
    for i, (kind, first) in enumerate(KINDS):
        for fixed in ([True] if first else [True, False]):
            for guard in ['any', 'center', 'before', 'after', 'empty']:
                if guard == 'empty' and (kind != 'W' or not first):
                    continue
                if kind == 'W' and not first and guard == 'center' and fixed:
                    continue
                if not first and kind == 'D' and guard in ('center', 'after'):
                    continue
                if kind == 'D' and fixed and guard != 'center':
                    yield i, fixed, guard, 6
                yield i, fixed, guard, {'D': 3, 'A': 6, 'W': 2}[kind]


CASES = tuple(cases())
LOOKUP = {v: i for i, v in enumerate(CASES, TARGET)}


def masks(gs):
    n = len(gs)
    out = []
    for parity, (bits, shifts) in enumerate(guarded.masks(gs)):
        assert len(bits) == BASE
        extra = tuple(bytearray(n) for _ in range(TARGET-BASE+len(CASES)))
        full = bits+extra
        d, m, f = bits[D], bits[M], bits[F]
        q = 1-2*parity
        clear = bytearray(n)
        for i in range(1, n-1):
            prev = i-q
            clear[i] = (gs[i] < 2 and not d[i+q] and not
                        (gs[i] == 1 and d[prev] and 0 <= prev-q < n and d[prev-q]))
        for i in range(1, n-1):
            a, b = i-q, i+q
            if not m[i] and (not m[b] or gs[b] == 1):
                full[NEAR+1][i] = 1
                full[NEAR][i] = not m[a]
            if clear[i] and clear[b]:
                full[FAR+1][i] = 1
                full[FAR][i] = clear[a]
            if d[i]:
                kind = 'D' if d[b] else 'A' if gs[b] > 1 else 'W'
                full[SOURCE+KINDS.index((kind, bool(f[i])))][i] = 1
            if not m[i]:
                continue
            for idx, (kind, first) in enumerate(KINDS):
                fixed = first or not m[a]
                if gs[i] >= 2:
                    if kind == 'W':
                        if f[i]:
                            continue
                        guard = 'center' if d[i] else 'any'
                    else:
                        guard = 'center' if f[i] and (first or kind == 'A') else 'any'
                elif not gs[i]:
                    if kind == 'D' and not first and m[b]:
                        guard = 'any'
                    else:
                        guard = 'before' if shifts[a] == q else 'after'
                elif kind == 'W':
                    if first and not m[a]:
                        continue
                    guard = 'empty' if first and d[a] else 'any'
                elif kind == 'D' and m[b] and (not first or m[a]):
                    guard = 'any'
                elif d[a]:
                    guard = 'before'
                else:
                    continue
                cost = 2 if kind == 'W' else 6 if kind == 'A' or (fixed and not m[b]) else 3
                full[LOOKUP[idx, fixed, guard, cost]][i] = 1
        out.append((full, shifts))
    return out


def events(w, t, n):
    for y in (0, 1):
        u = 2*y-1
        for z in range(2, n-2):
            for x in range(t+4, w-t-4):
                for key, (idx, fixed, guard, cost) in enumerate(CASES, TARGET):
                    test = (lift.bit(y, z, x, w, SOURCE+idx),
                            lift.bit(y, z-u, x, w, key),
                            lift.bit(y, z+u, x, w, NEAR+fixed),
                            lift.bit(y, z+2*u, x, w, FAR+fixed))
                    if guard != 'any':
                        delta = 0 if guard == 'center' else -1 if guard == 'after' else 1
                        bit = vacancy.FREE if guard == 'empty' else M
                        test += (lift.bit(y, z-2*u, x+delta*u, w, bit),)
                    yield (y, z, x, cost), test


def terms(w, t, n):
    yield from cascade.terms(w, t, n)
    for (_, _, _, cost), test in events(w, t, n):
        yield -cost, test


def plan(gs, w, t, off, data, log=None, *, additional=(), result=None):
    if result is None:
        result = cascade.plan(gs, w, t, off, data)
    pts, (slots, _, pairs), special = result
    owner = {v: i for i, v in slots.items()}
    selected = defaultdict(dict)
    for (y, z, x, cost), test in chain(events(w, t, len(off)//2), additional):
        if not all(data[a//2 % 2][0][k][j+off[a]] for a, k, j in test):
            continue
        a, mask, v = test[0]
        i = v+off[a]
        q = 1-2*(z % 2)
        start = min(i, i+q)
        if start not in pairs:
            assert test[2][1] == NEAR
            start = min(i, i-q)
        assert start in pairs and i not in selected[start]
        selected[start][i] = cost
        if log is not None:
            log.append((y, z, x, mask, i, start))
    for start, hits in selected.items():
        x, y, z = pts[start+1]
        q, u = 1-2*(z % 2), 2*y-1
        i = start+int(q < 0)
        j = i+q
        extra = 3 if hits.get(j) == 6 else 0
        assert sum(hits.values()) <= (2 if gs[j] == 1 else 6+extra)
        assert i not in special and j not in special
        left, mid, right = upstream.route(gs[i], gs[j], slots[i], slots[j], u)
        above = owner[mid]
        if gs[above]:
            assert gs[above] == 1 and above not in special
            special[above] = [pts[start+1]]
        pairs.remove(start)
        special[i], special[j] = left[::q], right[::q]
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
    return max((old.block(word, w, t), sheet(word, w, t)), key=lambda p: score(word, p))


def predictions(gs):
    h = len(gs)+1
    for j in range(9, h.bit_length()):
        size = 1 << j
        yield sum(core(gs[i:i+size-3]) for i in range(0, h-size+1, size))


def frequency(word):
    _, gs, _ = split(word)
    values = list(predictions(gs))
    return bool(values) and 10000*sum(values) >= (len(gs)+1)*len(values)


def new_class(word):
    return old.new_class(word, BOXES) or frequency(word)


def covered(word):
    return new_class(word) or old.covered(word)


def fast(word):
    path = old.fast(word)
    if word.count('H') < 512 or passes(word, score(word, path), (3, 4)) or not new_class(word):
        return path
    ids = [i for i, a in enumerate(word) if a == 'H']
    trial = flag_cycles.piece(word, ids, sheet)
    return max((path, trial), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
