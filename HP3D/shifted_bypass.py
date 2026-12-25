"""Keep the middle H by shifting the base of a whole prefix of P ladders."""
from fractions import Fraction

import cascade
from diagonal import D, F, M, T
import even_streaks as sheet_base
import flag_cycles
from fold import score, split
import lift
import shells
import slide
import tiered_groups as old
from tiered_groups import RATIO, passes, upper

DEPTHS = range(2, 17)
CLEAR = sheet_base.BASE+16*len(sheet_base.EVENS)
TWO = CLEAR+1


def index(n):
    return TWO+1+6*(n-2)


def masks(gs):
    result = []
    for p, (bits, shifts) in enumerate(sheet_base.masks(gs)):
        q = 1-2*p
        assert len(bits) == CLEAR
        row = bits+tuple(bytearray(len(gs)) for _ in range(2+6*len(DEPTHS)))
        d, m, fresh = (bits[k] for k in (D, M, T))
        for i in range(len(gs)):
            row[CLEAR][i] = not d[i]
            if not 0 <= i+q < len(gs):
                continue
            row[TWO][i] = not d[i] and not d[i+q]
            run = bool(d[i])
            clean = bool(fresh[i])
            for n in DEPTHS:
                if not 0 <= i-n*q < len(gs):
                    break
                h = i-(n-1)*q
                run = run and d[h]
                clean = clean and not m[h]
                k = index(n)
                if run and bits[F][h]:
                    row[k][i] = gs[i+q] == 1
                    row[k+1][i] = d[i+q]
                if clean and not m[i-n*q]:
                    row[k+2][i] = 1
                    row[k+3][i] = not m[i+q]
                if not d[h]:
                    row[k+4][i] = 1
                    row[k+5][i] = row[TWO][i]
        result.append((row, shifts))
    return result


def events(w, t, count):
    band = slide.band(w, t)
    for y in (0, 1):
        u = 2*y-1
        for z in range(2, count-2):
            for x in band:
                if x-2*u not in band:
                    continue
                for n in DEPTHS:
                    if x+n*u not in band:
                        break
                    k = index(n)
                    for long in (0, 1):
                        test = (lift.bit(y, z, x, w, k+long),
                                lift.bit(y, z-u, x, w, k+2+long),
                                lift.bit(y, z+u, x, w, k+4))
                        yield (y, z, x, n, long), test


def terms(w, t, count):
    yield from sheet_base.terms(w, t, count)
    for (y, z, x, n, _), event in events(w, t, count):
        u = 2*y-1
        yield -6, event
        yield -2, event[:2]+(lift.bit(y, z+u, x, w, index(n)+5),)
        yield -2, event+(lift.bit(1-y, z, x, w, TWO),)
        yield -2, event+(lift.bit(1-y, z+u, x, w, CLEAR),)


def plan(gs, w, t, offsets, data, log=None):
    result = sheet_base.plan(gs, w, t, offsets, data)
    pts, (slots, spare, pairs), special = result
    owner = {v: i for i, v in slots.items()}
    for (y, z, x, n, long), event in events(w, t, len(offsets)//2):
        if not all(data[a//2 % 2][0][k][v+offsets[a]] for a, k, v in event):
            continue
        i, j, _ = [v+offsets[a] for a, _, v in event]
        q, u = 1-2*(z % 2), 2*y-1
        start = min(i, i+q)
        center = x, y, z
        moved = pts[start+1]
        kind = 'pair'
        if start in pairs:
            assert moved == center and not long
            pairs.remove(start)
        else:
            if moved == slots[j]:
                assert long and special[j] == [center]
                del special[j]
                kind = 'exchange'
            else:
                assert moved == (x-u, y+u, z+u)
                high = owner[moved]
                if gs[high]:
                    assert gs[high] == 1 and special[high] == [center]
                    del special[high]
                kind = 'side'
            del special[i], special[i+q]
            pts[start+1] = center
        assert j not in special and i not in spare
        if long:
            assert spare[i+q][0] == slots[j-q]
        for r in range(n):
            a, c = i-r*q, j+r*q
            if r:
                assert spare[a][0] == slots[c]
                del spare[a]
            assert a not in special
            special[a] = cascade.route(gs[a], slots[a], slots[c], u, False)[::q]
        if log is not None:
            log.append((y, z, x, n, long, i, j, kind))
    return result


def sheet(word, w, t):
    head, gs, tail = split(word)
    n = (len(gs)+1)//(2*w) if w else 0
    if t < 1 or w < 2*t+6 or n < 1:
        raise ValueError('Need t >= 1, w >= 2t+6 and at least 2w H sites')
    data = masks(gs)
    off = slide.choose(data, w, t, n, terms, arity=5)
    return slide.build(head, gs, tail, *plan(gs, w, t, off, data))


def addition(counts, h):
    value = 0
    for a, b in (counts, counts[::-1]):
        for n in DEPTHS:
            k = index(n)
            base = a[k]*b[k+2]+a[k+1]*b[k+3]
            value += base*(b[k+4]*(3*h+a[TWO]+b[CLEAR])+h*b[k+5])
    return Fraction(value, 2*h**3)


def core(gs):
    h = len(gs)+1
    counts = [[sum(row) for row in flags] for flags, _ in masks(gs)]
    g = sum(v > 0 for v in gs)
    ell = sum(v >= 2 for v in gs)
    r = sum(v > 0 and not (i and gs[i-1]) for i, v in enumerate(gs))
    return (cascade.margin(counts, h, g, r, ell, sheet_base.old.terms)
            +sheet_base.addition(counts, h)+addition(counts, h))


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
