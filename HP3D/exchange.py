"""Exchange an exterior P with a displaced H. See EXCHANGE.md."""

import duet
import endcap
import lift
import shells
import slide
import streak
import vacancy
from diagonal import D, DD, F, M, T
from fold import ladder, move, score, split

LAST, GUARDED, ZERO, YY, ONE, AFTER, CLEAR = range(38, 45)


def masks(gs):
    data = []
    for p, (bits, shifts) in enumerate(endcap.masks(gs)):
        q = 1-2*p
        last, guarded, zero, yy, one, after = (bytearray(len(gs)) for _ in range(6))
        clear = bytearray(not b for b in bits[D])
        for i in range(len(gs)):
            need = 0 <= i-q < len(gs) and bits[D][i-q]
            if gs[i] == 1:
                (after if need else one)[i] = 1
            if 0 <= i+q < len(gs):
                yy[i] = bits[vacancy.SAFE][i] and bits[vacancy.SAFE][i+q]
                if bits[M][i] and not bits[M][i+q]:
                    if gs[i] == 1:
                        (guarded if need else last)[i] = 1
                    elif not gs[i]:
                        zero[i] = 1
        data.append((bits+(last, guarded, zero, yy, one, after, clear), shifts))
    return data


def events(w, t, n):
    for (y, z, x), _ in lift.trials(w, t, n):
        u = 2*y-1
        if x-u not in slide.band(w, t) or x+u not in slide.band(w, t):
            continue
        free = lift.bit(y, z-2*u, x+u, w, vacancy.FREE)
        for first, second in ((streak.INNER, LAST), (streak.INNER, GUARDED),
                              (DD, ZERO), (duet.TWO, YY),
                              (endcap.FINAL_LONG, ONE), (endcap.FINAL_LONG, AFTER)):
            event = (lift.bit(y, z, x, w, first), lift.bit(y, z-u, x, w, second))
            if second in (GUARDED, ZERO, AFTER):
                event += (free,)
            if first == endcap.FINAL_LONG:
                event += (lift.bit(y, z+u, x, w, CLEAR),)
            yield (y, z, x), event


def terms(w, t, n):
    yield from endcap.terms(w, t, n)
    for _, event in events(w, t, n):
        second = event[1][1]
        yield (-5 if second == YY else -9 if second == ZERO else -4), event


def plan(gs, w, t, off, data, additional=()):
    result = endcap.plan(gs, w, t, off, data, additional)
    pts, (slots, spare, pairs), special = result
    exchanges = []
    for (y, z, x), event in events(w, t, len(off)//2):
        second = event[1][1]
        if second == YY:
            continue
        if not all(data[a//2 % 2][0][b][j+off[a]] for a, b, j in event):
            continue
        i, j, *far = [v+off[a] for a, _, v in event]
        q, u = (-1)**z, 2*y-1
        if data[z % 2][0][F][i] and (second == ZERO or data[1-z % 2][0][T][j]):
            assert (spare[i][0] == slots[j] if second == ZERO else i in special)
            continue
        start = min(i, i+q)
        if start not in pairs:
            assert min(i, i-q) in pairs
            continue
        pairs.remove(start)
        assert i+q in spare and i not in spare
        if second == ZERO:
            owner = j+q
            assert spare[owner][0] == slots[j] and owner not in special
            spare[owner] = slots[far[0]], q > 0
            spare[i] = slots[j], q < 0
        else:
            exchanges.append((i, j, q, (x, y, z)))
    # Release decisions can change the second gap's spare.
    for i, j, q, hole in exchanges:
        assert i not in special and i+q not in special and j not in special
        mid = max(i, i+q)
        assert pts[mid] == hole and spare[i+q][1] == (q < 0)
        pts[mid] = slots[j]
        special[j] = [hole]
        outward = (0, 2*hole[1]-1, 0)
        special[i] = ladder(gs[i], slots[i], move(slots[j], outward), outward)[::q]
        special[i+q] = ladder(gs[i+q], slots[i+q], spare[i+q][0], outward)[::q]
    return result


def sheet(word, w, t):
    head, gs, tail = split(word)
    if w < 2*t+6 or t < 1 or len(gs)+1 < 2*w:
        raise ValueError('Need t >= 1, w >= 2t+6 and at least 2w H sites')
    data = masks(gs)
    off = slide.choose(data, w, t, (len(gs)+1)//(2*w), terms, arity=5)
    return slide.build(head, gs, tail, *plan(gs, w, t, off, data))


def block(word, w, t):
    return max((endcap.block(word, w, t), sheet(word, w, t)), key=lambda p: score(word, p))


def fast(word):
    return vacancy.improve(word, endcap.fast(word), sheet, block)


def solve(word):
    """Exact fallback may be expensive. See EXCHANGE.md."""
    path = vacancy.improve(word, endcap.solve(word), sheet, block)
    if not shells.passes(word, score(word, path), (369, 500)):
        return shells.exact(word)
    return path
