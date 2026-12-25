"""Start a transfer inside a run of successful transverse requests. See FOURTH.md."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import groupby
from math import prod

import cascade
import duet
import exchange
import guarded
import lift
import runtrade
import shells
import slide
import streak
import upper_hole
import vacancy
from diagonal import D, DD, F, M, SINGLE
from fold import ladder, move, score, split
from overlap import passes

DEPTHS = range(2, 9)
BASE = max(upper_hole.END.values())+1
LOW, WATCH, ABOVE, HERE, NEXT, INSIDE, OFFSET = range(BASE, BASE+7)
ALL, W, A, FIRST, TWO, FOUR, MID, WALL, EMPTY, STRIDE = range(10)
ARITY = 8


def masks(gs):
    out = []
    for p, (bits, shifts) in enumerate(upper_hole.masks(gs)):
        q = 1-2*p
        assert len(bits) == BASE
        ext = tuple(bytearray(len(gs)) for _ in range(OFFSET-BASE+STRIDE*len(DEPTHS)))
        low, watch, above, here, following, inside = ext[:6]
        for i in range(len(gs)):
            if not (0 <= i-q < len(gs) and 0 <= i+q < len(gs)):
                continue
            low[i] = not bits[M][i] or (gs[i] == 1 and not bits[D][i-q])
            watch[i] = not bits[D][i] and not bits[D][i-q]
            above[i] = not bits[guarded.SHORT][i] and not bits[vacancy.LONG][i+q]
            here[i] = above[i] and bits[F][i]
            following[i] = above[i] and bits[F][i+q]
            inside[i] = above[i] and bits[streak.INNER][i]
            for n in DEPTHS:
                if not 0 <= i-n*q < len(gs):
                    break
                b = OFFSET-BASE+STRIDE*(n-2)
                if bits[F][i] and not any(bits[D][i-r*q] for r in range(1, n)):
                    ext[b+ALL][i] = 1
                    ext[b+W][i] = bits[SINGLE][i]
                    ext[b+A][i] = bits[guarded.FINAL_LONG][i]
                    ext[b+FIRST][i] = bits[DD][i]
                    ext[b+TWO][i] = bits[duet.TWO][i]
                    ext[b+FOUR][i] = bits[vacancy.FOUR][i]
                if bits[F][i-(n-1)*q] and all(bits[D][i-r*q] for r in range(n)):
                    ext[b+MID][i] = 1
                    ext[b+WALL][i] = bits[runtrade.FOUR_TARGETS][i]
                ext[b+EMPTY][i] = not any(bits[M][i-r*q] for r in range(n+1))
        out.append((bits+ext, shifts))
    return out


def events(w, t, count):
    band = slide.band(w, t)
    for y in (0, 1):
        u = 2*y-1
        for z in range(2, count-2):
            if not 0 <= z-4*u < count:
                continue
            for x in band:
                if x-3*u not in band:
                    continue
                for n in DEPTHS:
                    if x+n*u not in band:
                        break
                    b = OFFSET+STRIDE*(n-2)
                    tests = (b+ALL, b+MID, b+EMPTY, LOW, WATCH, ABOVE)
                    yield (y, z, x, n), tuple(lift.bit(y, z-r*u, x, w, k)
                                               for k, r in zip(tests, (0, 1, 2, 3, 4, -1)))


def changes(w, t, count):
    for (y, z, x, n), factors in events(w, t, count):
        u, b = 2*y-1, OFFSET+STRIDE*(n-2)

        def use(src=ALL, mid=MID, above=ABOVE):
            a, j, k, low, watch, high = factors
            return ((a[0], b+src, a[2]), (j[0], b+mid, j[2]), k, low, watch,
                    (high[0], above, high[2]))

        yield -9, factors
        yield -5, use(W)
        yield -9, use(A)
        yield 5, use(TWO)
        yield 5, use(FOUR, WALL)
        # Same-face vertical/diagonal starts, plus the half edge from FORCED.
        yield 2, use(above=HERE)
        yield 2, use(above=NEXT)
        yield 1, use(FIRST, above=INSIDE)
        for a, h in ((x, z), (x+u, z), (x, z+u)):
            yield 2, (*factors, lift.bit(1-y, h, a, w, D), lift.bit(1-y, h+u, a, w, M))
        # CLEAR implies ABOVE. Return the payment on this canceled center.
        far = lift.bit(y, z+2*u, x, w, guarded.CLEAR)
        yield 3, (*use(FIRST, above=guarded.CLEAR), far)
        yield 6, (*use(A, above=guarded.CLEAR), far)


def terms(w, t, count):
    yield from upper_hole.basic_terms(w, t, count)
    yield from changes(w, t, count)


def turn(m, c, u):
    """From C1 to C0, using only elevated sites on the fourth row."""
    first, out = move(c, (u, 0, 0)), (0, u, 0)
    a, b = move(c, out), move(c, (0, u, -u))
    detour = [] if m == 2 else [a] if m == 3 else ladder(m-2, a, b, out)
    return [first, *detour, c]


def plan(gs, w, t, off, data, log=None):
    moves = {}
    for (y, z, x, n), event in events(w, t, len(off)//2):
        if all(data[a//2 % 2][0][b][j+off[a]] for a, b, j in event):
            i, j, k = [v+off[a] for a, _, v in event[:3]]
            assert i not in moves
            moves[i] = j, k, n, 2*y-1, (-1)**z
            if log is not None:
                log.append((i, j, k, n))
    result = exchange.plan(gs, w, t, off, data, moves)
    pts, (slots, spare, pairs), special = result
    for i, (j, k, n, u, q) in moves.items():
        assert i not in spare and i not in special and min(i, i+q) not in pairs
        spare[i] = slots[j], q < 0
        for r in range(n):
            h = j+r*q
            assert h not in special and spare[h][0] == slots[k-r*q]
            c = spare.pop(h)[0]
            route = cascade.route(gs[h], slots[h], c, u, False) if r else turn(gs[h], c, u)
            special[h] = route[::-q]
    guarded.apply(gs, w, t, off, data, result, skip=moves)
    return upper_hole.apply(gs, w, t, off, data, result)


def sheet(word, w, t):
    head, gs, tail = split(word)
    n = (len(gs)+1)//(2*w) if w else 0
    if t < 1 or w < 2*t+6 or n < 1:
        raise ValueError('Need t >= 1, w >= 2t+6 and at least 2w H sites')
    data = masks(gs)
    off = slide.choose(data, w, t, n, terms, arity=ARITY)
    return slide.build(head, gs, tail, *plan(gs, w, t, off, data))


@cache
def bulk(objective=terms):
    # One column on both faces at both parities, with a four-height margin.
    w = 28
    anchors = {(slide.row(y, z), slide.index(y, z, 14, w))
               for z in (4, 5) for y in (0, 1)}
    costs = Counter()
    for c, factors in objective(w, 1, 10):
        a, _, v = factors[0]
        if (a, v) in anchors:
            assert len({row for row, _, _ in factors}) == len(factors) <= ARITY
            costs[tuple(sorted((row//2 % 2, k) for row, k, _ in factors))] += c
    return tuple((c, keys) for keys, c in costs.items() if c)


def margin(counts, h, g, r, ell, objective=terms):
    loss = sum(c*prod(counts[p][k] for p, k in keys)*h**(ARITY-len(keys))
               for c, keys in bulk(objective))
    return Fraction(22*g+9*(r+ell)-4*h, 16)-Fraction(loss, 8*h**(ARITY-1))


def core(gs):
    counts = [[sum(row) for row in flags] for flags, _ in masks(gs)]
    g = sum(v > 0 for v in gs)
    ell = sum(v >= 2 for v in gs)
    r = sum(v > 0 and (i == 0 or gs[i-1] == 0) for i, v in enumerate(gs))
    return margin(counts, len(gs)+1, g, r, ell)


def block(word, w, t):
    return max((upper_hole.block(word, w, t), sheet(word, w, t)),
               key=lambda path: score(word, path))


def fast(word):
    path = upper_hole.fast(word)
    if word.count('H') < 512 or passes(word, score(word, path), (3, 4)):
        return path
    return vacancy.improve(word, path, sheet, block)


def predictions(gs):
    h = len(gs)+1
    for j in range(9, h.bit_length()):
        size = 1 << j
        yield sum(core(gs[i:i+size-3]) for i in range(0, h-size+1, size))


def mixed(gs):
    """Read each positive block and the zeros that follow it."""
    runs = iter(groupby(gs, key=bool))
    if not gs:
        return False
    for pos, gaps in runs:
        body = [min(v, 2) for v in gaps]
        if not pos or body[0] != 1 or body[-1] != 1:
            return False
        zeros = sum(1 for _ in next(runs, (False, ()))[1])
        extra = int(body.count(1) == 3)
        a = len(body)-2-2*extra
        if a < 8 or not 30*a <= 10*zeros <= 39*a+8+50*extra:
            return False
        first = [1]+[2]*a+[1]+[2, 1]*extra
        if body != first and body != first[::-1]:
            return False
    return True


def new_class(word):
    _, gs, _ = split(word)
    if mixed(gs):
        return True
    values = list(predictions(gs))
    return bool(values) and 10000*sum(values) >= (len(gs)+1)*len(values)


def covered(word):
    return new_class(word) or upper_hole.covered(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, guarded.RATIO):
        return path
    return shells.exact(word)
