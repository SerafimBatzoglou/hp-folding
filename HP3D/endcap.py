"""Use the last blocked request of each run. See ENDCAP.md."""

import duet
import forced
import lift
import shells
import slide
import trio
import vacancy
from diagonal import D, F
from fold import ladder, move, score, split

FINAL1, FINAL_LONG = range(36, 38)
WHOLE = (duet.TWO, trio.THREE, vacancy.FOUR, vacancy.FIVE, vacancy.SIX)


def masks(gs):
    data = []
    for p, (bits, shifts) in enumerate(forced.masks(gs)):
        q = 1-2*p
        one, long = bytearray(len(gs)), bytearray(len(gs))
        for i, request in enumerate(bits[D]):
            if request and 0 <= i+q < len(gs) and not bits[D][i+q]:
                long[i] = gs[i+q] >= 2
                one[i] = gs[i+q] == 1 and not bits[F][i]
        data.append((bits+(one, long), shifts))
    return data


def events(w, t, n):
    for kind in (lift.trials, vacancy.reroute, vacancy.vacancies):
        for pos, ((row, _, index), *rest) in kind(w, t, n):
            yield kind, pos, ((row, FINAL1, index), *rest)
            if kind != vacancy.vacancies:
                yield kind, pos, ((row, FINAL_LONG, index), *rest)


def terms(w, t, n):
    for cost, factors in forced.terms(w, t, n):
        # Omit both the whole-run and suffix discounts on this sheet.
        if cost != -5 or factors[0][1] not in WHOLE:
            yield cost, factors
    for _, _, event in events(w, t, n):
        yield (-5 if event[0][1] == FINAL1 else -9), event


def plan(gs, w, t, off, data, additional=()):
    result = vacancy.plan(gs, w, t, off, data, additional)
    pts, (slots, spare, pairs), special = result
    for kind, (y, z, x), event in events(w, t, len(off)//2):
        if not all(data[a//2 % 2][0][k][j+off[a]] for a, k, j in event):
            continue
        i, j, k = [v+off[a] for a, _, v in event]
        q, u = (-1)**z, 2*y-1
        if data[z % 2][0][F][i]:
            # Already canceled by the original rule with a matched successor.
            assert event[0][1] == FINAL_LONG and i in spare
            continue
        start = min(i, i+q)
        if start not in pairs:
            assert min(i, i-q) in pairs  # Covered by its predecessor.
            continue
        pairs.remove(start)
        assert i not in spare and i not in special
        if kind == lift.trials:
            assert spare[j][0] == slots[k] and j not in special
            del spare[j]
            side = (0, u, -u)
            special[j] = ladder(gs[j], move(pts[j], side), move(pts[j+1], side), (0, u, 0))
            spare[i] = slots[j], q < 0
        elif kind == vacancy.reroute:
            owner = j+(q if event[1][1] == vacancy.BEFORE else -q)
            assert spare[owner][0] == slots[j] and owner not in special
            spare[owner] = slots[k], q > 0
            spare[i] = slots[j], q < 0
        else:
            hole = (x, y, z-u)
            second = min(j, j-q)
            assert second in pairs and pts[second+1] == hole
            assert gs[i+q] == 1 and i+q not in special
            spare[i] = slots[i+q], q < 0
            special[i+q] = [hole]
    return result


def sheet(word, w, t):
    head, gs, tail = split(word)
    if w < 2*t+6 or t < 1 or len(gs)+1 < 2*w:
        raise ValueError('Need t >= 1, w >= 2t+6 and at least 2w H sites')
    data = masks(gs)
    off = slide.choose(data, w, t, (len(gs)+1)//(2*w), terms, arity=5)
    return slide.build(head, gs, tail, *plan(gs, w, t, off, data))


def block(word, w, t):
    return max((forced.block(word, w, t), sheet(word, w, t)), key=lambda p: score(word, p))


def fast(word):
    return vacancy.improve(word, forced.fast(word), sheet, block)


def solve(word):
    """All lengths, with an expensive exact fallback on a bounded H count."""
    path = vacancy.improve(word, forced.solve(word), sheet, block)
    if not shells.passes(word, score(word, path), (2951, 4000)):
        return shells.exact(word)
    return path


if __name__ == '__main__':
    import sys
    word = sys.argv[1]
    path = solve(word)
    print(score(word, path), path)
