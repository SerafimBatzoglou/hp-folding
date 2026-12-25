"""Recognize when lifts, releases and end transfers cannot compete."""

import cascade
from diagonal import D, F, M, T
import flag_cycles
from fold import score, split
import lift
import near_slots as old
from near_slots import RATIO, passes, upper
import shells
import slide
import vacancy


# Target types, then third-row tests.
BASE = old.TARGET+len(old.CASES)
(OWNER, FREE_OWNER, LATE_LONG, FIRST_LONG, FIRST_SHORT,
 END_AFTER, END_OTHER, RUN_END, BLOCK, VACANT, VERTICAL) = range(BASE, BASE+11)


def rules():
    for idx, (kind, first) in enumerate(old.KINDS, old.SOURCE):
        cost = {'W': 2, 'D': 3, 'A': 6}[kind]
        if kind == 'D' and not first:
            continue
        # The ineligible owner lies to the successor side.
        yield idx, OWNER, first, vacancy.FREE, -1, cost
        yield idx, FREE_OWNER, True, vacancy.FREE, -1, cost
        if kind == 'W':
            yield idx, LATE_LONG, first, vacancy.FREE, 0, cost
            yield idx, FIRST_LONG, first, VACANT, 0, cost
            yield idx, FIRST_SHORT, first, VERTICAL if first else BLOCK, 0, cost
        else:
            yield idx, F, first, RUN_END, 0, cost
        if kind == 'D':
            yield idx, END_OTHER, True, None, 0, 6
            yield idx, END_AFTER, True, vacancy.FREE, 1, 6


RULES = tuple(rules())


def masks(gs):
    n = len(gs)
    result = []
    for parity, (row, shifts) in enumerate(old.masks(gs)):
        assert len(row) == BASE
        row = row+tuple(bytearray(n) for _ in range(11))
        q = 1-2*parity
        m, d, f = row[M], row[D], row[F]
        for i in range(1, n-1):
            a, b = i-q, i+q
            if (not gs[i] and m[i] and gs[b] > 1 and not d[b]
                    and 0 <= b+q < n and d[b+q]):
                row[OWNER if m[a] else FREE_OWNER][i] = 1
            if d[i]:
                if f[i]:
                    row[FIRST_LONG if gs[b] > 1 else FIRST_SHORT][i] = 1
                elif gs[b] > 1:
                    row[LATE_LONG][i] = 1
            if gs[i] == 1 and m[a] and not m[b]:
                row[END_AFTER if d[a] else END_OTHER][i] = 1
            row[RUN_END][i] = m[a] and not m[i]
            row[BLOCK][i] = m[a] or m[i]
            row[VACANT][i] = row[BLOCK][i] and not row[vacancy.SAFE][i]
            row[VERTICAL][i] = row[T][i] or row[RUN_END][i]
        result.append((row, shifts))
    return result


def events(w, t, n):
    for y in (0, 1):
        u = 2*y-1
        for z in range(2, n-2):
            for x in range(t+4, w-t-4):
                for source, target, fixed, test, shift, cost in RULES:
                    factors = (lift.bit(y, z, x, w, source),
                               lift.bit(y, z-u, x, w, target),
                               lift.bit(y, z+u, x, w, old.NEAR+fixed),
                               lift.bit(y, z+2*u, x, w, old.FAR+fixed))
                    if test is not None:
                        factors += (lift.bit(y, z-2*u, x+shift*u, w, test),)
                    yield (y, z, x, cost), factors


def terms(w, t, n):
    yield from old.terms(w, t, n)
    for (_, _, _, cost), factors in events(w, t, n):
        yield -cost, factors


def plan(gs, w, t, off, data, log=None):
    return old.plan(gs, w, t, off, data, log, additional=events(w, t, len(off)//2))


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


def new_class(word):
    _, gs, _ = split(word)
    values = list(predictions(gs))
    return bool(values) and 10000*sum(values) >= (len(gs)+1)*len(values)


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
