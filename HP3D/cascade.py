
"""Consecutive transverse ladders and two-miss streaks. See CASCADE.md."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import prod

import exchange
import lift
import runtrade
import slide
import vacancy
import wide
from diagonal import D, F, M
from fold import ladder, move, score, split

DEPTHS = range(2, 9)

# Body, minimum and maximum number of following HH gaps.
UNITS = (
    ('112121201222221122221', 25, 75),
    ('221222212202211221211', 29, 77),
    ('2122121100222221222', 24, 66),
    ('21222222102112122112', 20, 78),
    ('11222221220001221122122', 29, 72),
    ('12121212100022212222212212', 33, 84),
)

# One factor per row. All masks are anchored at the second miss or lifted end.
PAIR = 46
TARGET = PAIR+4
GUARD = TARGET+12
SHIFT = GUARD+1


def masks(gs):
    result = []
    for p, (bits, shifts) in enumerate(runtrade.masks(gs)):
        q = 1-2*p
        extra = [bytearray(len(gs)) for _ in range(SHIFT-PAIR+3*len(DEPTHS))]
        d, m, f, safe = (bits[b] for b in (D, M, F, vacancy.SAFE))
        assert len(bits) == PAIR
        for i in range(len(gs)):
            extra[GUARD-PAIR][i] = m[i] and not safe[i]
            if not (0 <= i-2*q < len(gs) and 0 <= i+q < len(gs)):
                continue
            if d[i] and d[i-q]:
                extra[2*d[i-2*q]+d[i+q]][i] = 1
            if m[i-q] and gs[i]:
                for inside in (0, 1):
                    if inside and m[i+q]:
                        continue
                    for late in (0, 1):
                        if late:
                            if m[i-2*q]:
                                continue
                        elif not (safe[i-q] or f[i-q]):
                            continue
                        # At most one of the two targets starts a D run.
                        probe = 2 if f[i] else 1 if not late and f[i-q] else 0
                        if not (late or inside or probe):
                            continue
                        extra[TARGET-PAIR+3*(2*late+inside)+probe][i] = 1
            if not (0 <= i+2*q < len(gs) and 0 <= i-4*q < len(gs)):
                continue
            for n in DEPTHS:
                if not 0 <= i-n*q < len(gs):
                    break
                base = SHIFT-PAIR+3*(n-2)
                four = d[i] and d[i-q] and d[i-2*q] and f[i-3*q]
                if (d[i] and gs[i+q] == 1 and not f[i-q] and not four
                        and not d[i-(n-1)*q]):
                    extra[base][i] = 1
                if (gs[i+q] == 1 and not d[i+2*q] and f[i-(n-1)*q]
                        and all(d[i-j*q] for j in range(n))):
                    extra[base+1][i] = 1
                if not any(m[i-j*q] for j in range(-1, n+1)):
                    extra[base+2][i] = 1
        result.append((bits+tuple(extra), shifts))
    return result


def events(w, t, count, physical=False):
    band = slide.band(w, t)
    for y in (0, 1):
        u = 2*y-1
        for z in range(2, count-2):
            for x in band:
                if x+2*u not in band or x-2*u not in band:
                    continue
                if not physical:
                    for kind, probes in enumerate(((1, 2), (0, 1, 2), (0, 2), (0, 2))):
                        for check in probes:
                            event = (lift.bit(y, z, x, w, PAIR+kind),
                                     lift.bit(y, z-u, x, w, TARGET+3*kind+check))
                            if check:
                                guard = M if check == 1 else GUARD
                                event += (lift.bit(y, z-2*u, x+(2-check)*u, w, guard),)
                            yield (y, z, x, 0), event
                for n in DEPTHS:
                    if x+max(4, n)*u not in band:
                        continue
                    base = SHIFT+3*(n-2)
                    yield (y, z, x, n), tuple(lift.bit(y, z-a*u, x, w, base+a)
                                               for a in range(3))


def terms(w, t, count):
    yield from runtrade.terms(w, t, count)
    for _, event in events(w, t, count):
        yield -5, event


@cache
def bulk(objective=terms):
    """Collect one column for the two faces and both height parities."""
    w = 28
    anchors = {(slide.row(y, z), slide.index(y, z, 14, w))
               for z in (4, 5) for y in (0, 1)}
    out = Counter()
    for c, factors in objective(w, 1, 10):
        a, _, v = factors[0]
        if (a, v) in anchors:
            out[tuple(sorted((row//2 % 2, k) for row, k, _ in factors))] += c
    return tuple((c, keys) for keys, c in out.items() if c)


def margin(counts, h, g, r, ell, objective=terms):
    """Predicted total sheet surplus over three quarters of U0."""
    loss = sum(c*prod(counts[p][k] for p, k in keys)*h**(5-len(keys))
               for c, keys in bulk(objective))
    return Fraction(22*g+9*(r+ell)-4*h, 16)-Fraction(loss, 8*h**4)


def core(gs):
    counts = [[sum(row) for row in flags] for flags, _ in masks(gs)]
    g = sum(v > 0 for v in gs)
    ell = sum(v >= 2 for v in gs)
    r = sum(v > 0 and (i == 0 or gs[i-1] == 0) for i, v in enumerate(gs))
    return margin(counts, len(gs)+1, g, r, ell)


def predictions(gs):
    h = len(gs)+1
    for j in range(9, h.bit_length()):
        size = 1 << j
        yield sum(core(gs[i:i+size-3]) for i in range(0, h-size+1, size))


def mixed(gs):
    """Read the whole string in either direction, allowing two short end pieces."""
    types = ''.join(str(min(2, k)) for k in gs)
    return sequence(types) or sequence(types[::-1])


def sequence(types):
    reach = bytearray(len(types)+1)
    for j, flag in enumerate(types):
        if flag == '0' or (j > 110 and not reach[j]):
            continue
        for body, lo, hi in UNITS:
            if not types.startswith((body, body[::-1]), j):
                continue
            k = j+len(body)
            for z in range(1, hi+1):
                if k+z > len(types) or types[k+z-1] != '0':
                    break
                if z >= lo:
                    if k+z >= len(types)-110:
                        return True
                    reach[k+z] = 1
    return False


def new_class(word):
    _, gs, _ = split(word)
    if mixed(gs):
        return True
    values = list(predictions(gs))
    return bool(values) and 10000*sum(values) >= (len(gs)+1)*len(values)


def covered(word):
    return wide.covered(word) or new_class(word)


def route(length, a, b, u, final):
    """In scan order. A is the regular slot, B the slot one step down."""
    out = (0, u, 0)
    first = move(b, (u, 0, 0))
    last = b if final else a
    if length == 2:
        return [first, last]
    r = move(b, out)
    s = move(last, (-u, u, 0) if final else out)
    middle = [r] if length == 3 else ladder(length-2, r, s, out)
    return [first, *middle, last]


def plan(gs, w, t, offsets, data, log=None):
    result = exchange.plan(gs, w, t, offsets, data)
    pts, (slots, spare, pairs), special = result
    for (y, z, x, n), event in events(w, t, len(offsets)//2, True):
        if not all(data[row//2 % 2][0][bit][v+offsets[row]] for row, bit, v in event):
            continue
        i, j, k = [v+offsets[row] for row, _, v in event]
        q, u = (-1)**z, 2*y-1
        start = min(i, i+q)
        if log is not None:
            log.append((i, j, k, n, start in pairs))
        if start not in pairs:
            assert min(i, i-q) in pairs
            continue
        assert i not in spare and i not in special and i+q not in special
        assert pts[start+1] == (x, y, z) and gs[i+q] == 1
        pairs.remove(start)
        spare[i] = slots[j], q < 0
        for r in range(n):
            h = j+r*q
            assert h not in special and spare[h][0] == slots[k-r*q]
            below = spare.pop(h)[0]
            special[h] = route(gs[h], slots[h], below, u, r == 0)[::-q]
    return result


def sheet(word, w, t):
    head, gs, tail = split(word)
    if t < 1 or w < 2*t+6 or len(gs)+1 < 2*w:
        raise ValueError('Need t >= 1, w >= 2t+6 and at least 2w H sites')
    data = masks(gs)
    off = slide.choose(data, w, t, (len(gs)+1)//(2*w), terms, arity=5)
    return slide.build(head, gs, tail, *plan(gs, w, t, off, data))


def block(word, w, t):
    return max((runtrade.block(word, w, t), sheet(word, w, t)), key=lambda p: score(word, p))


def fast(word):
    path = wide.fast(word)
    if wide.overlap.passes(word, score(word, path), (3, 4)):
        return path
    path = vacancy.improve(word, path, sheet, block)
    if not wide.overlap.passes(word, score(word, path), (3, 4)):
        _, gs, _ = split(word)
        if sequence(''.join(str(min(2, k)) for k in reversed(gs))):
            path = vacancy.improve(word[::-1], path[::-1], sheet, block)[::-1]
    return path


def solve(word):
    path = fast(word)
    ratio = (3, 4) if covered(word) else (7403, 10000)
    if wide.overlap.passes(word, score(word, path), ratio):
        return path
    return wide.overlap.shells.exact(word)
