"""Move a single P into the empty station left by an adjacent two-long repair."""

from math import isqrt

import duet
import lift
import release
import shells
import slide
import trio
from diagonal import D, M, F, T, SINGLE
from fold import score, split
from scales import join

BEFORE, AFTER, FREE, LONG, SAFE, FOUR, WALL4 = range(15, 22)
FIVE, SIX, LIFT5, SHORT5, WALL6 = range(22, 27)


def masks(gs):
    out = []
    for p, ((bits, shifts), (flags, _)) in enumerate(zip(trio.masks(gs), release.masks(gs))):
        q = 1-2*p
        long = bytearray(b and 0 <= i+q < len(gs) and gs[i+q] >= 2
                         for i, b in enumerate(bits[F]))
        safe = bytearray(b and gs[i] > 0 and not bits[F][i] and not bits[T][i]
                         for i, b in enumerate(bits[M]))
        pair, four, wall4 = (bytearray(len(gs)) for _ in range(3))
        five, six, lift5, short5, wall6 = (bytearray(len(gs)) for _ in range(5))
        for i in range(len(gs)):
            if 0 <= i+q < len(gs):
                pair[i] = safe[i] and bits[M][i+q]
            if 0 <= i+3*q < len(gs):
                wall4[i] = pair[i] and bits[M][i+2*q] and bits[M][i+3*q]
                four[i] = (bits[F][i] and all(bits[D][i+j*q] for j in (1, 2, 3))
                           and not (0 <= i+4*q < len(gs) and bits[D][i+4*q]))
            if 0 <= i+4*q < len(gs):
                full = all(bits[M][i+j*q] for j in range(1, 5))
                lift5[i] = bits[F][i] and full
                short5[i] = bits[T][i] and full
                five[i] = (bits[F][i] and all(bits[D][i+j*q] for j in range(1, 5))
                           and not (0 <= i+5*q < len(gs) and bits[D][i+5*q]))
            if 0 <= i+5*q < len(gs):
                wall6[i] = wall4[i] and bits[M][i+4*q] and bits[M][i+5*q]
                six[i] = (bits[F][i] and all(bits[D][i+j*q] for j in range(1, 6))
                          and not (0 <= i+6*q < len(gs) and bits[D][i+6*q]))
        # Exclude all assigned zeros as first targets of the two-miss rule.
        bits = bits[:duet.WALL]+(pair,)+bits[duet.WALL+1:]
        extra = (long, safe, four, wall4, five, six, lift5, short5, wall6)
        out.append((bits+flags[release.BEFORE:]+extra, shifts))
    return out


def reroute(w, t, n):
    for coord, (a, b, c) in release.trials(w, t, n):
        yield coord, (a, (b[0], b[1]+5, b[2]), (c[0], FREE, c[2]))


def vacancies(w, t, n):
    for (y, z, x), _ in lift.trials(w, t, n):
        u = 2*y-1
        yield (y, z, x), (lift.bit(y, z, x, w, SINGLE), lift.bit(y, z-u, x, w, LONG),
                          lift.bit(y, z-2*u, x, w, SAFE))


def terms(w, t, n):
    yield from trio.terms(w, t, n)
    yield from lift.change_terms(w, reroute(w, t, n))
    yield from lift.change_terms(w, vacancies(w, t, n))
    for _, event in vacancies(w, t, n):
        yield 2, event  # The downstream vertical deletion credit can be lost.
    band = slide.band(w, t)
    for y in (0, 1):
        u = 2*y-1
        for z in range(n):
            if 0 <= z-u < n:
                for x in band:
                    if x-3*u in band:
                        yield -5, (lift.bit(y, z, x, w, FOUR), lift.bit(y, z-u, x, w, WALL4))
                    if x-4*u in band and 2 <= z < n-2:
                        src = lift.bit(y, z, x, w, FIVE)
                        yield -5, (src, lift.bit(y, z-u, x, w, SHORT5))
                        yield -5, (src, lift.bit(y, z-u, x, w, LIFT5),
                                   lift.bit(y, z-2*u, x, w, lift.FREE))
                    if x-5*u in band:
                        yield -5, (lift.bit(y, z, x, w, SIX), lift.bit(y, z-u, x, w, WALL6))


def plan(gs, w, t, offsets, data, additional=()):
    assigned, moves = {}, {}
    n = len(offsets)//2
    for (_, z, _), event in reroute(w, t, n):
        if all(data[a//2 % 2][0][k][i+offsets[a]] for a, k, i in event):
            i, zero, far = [j+offsets[a] for a, _, j in event]
            q = (-1)**z
            owner = zero+(q if event[1][1] == BEFORE else -q)
            assigned[i] = zero, owner, far
    for (y, z, x), event in vacancies(w, t, n):
        if all(data[a//2 % 2][0][k][i+offsets[a]] for a, k, i in event):
            i, j, _ = [v+offsets[a] for a, _, v in event]
            moves[i] = (i+(-1)**z, j, (x, y, z+1-2*y))
    assert not (assigned.keys() & moves.keys())
    canceled = assigned.keys() | moves.keys()
    assert canceled.isdisjoint(additional)
    result = lift.plan(gs, w, t, offsets, data, canceled | set(additional))
    pts, (slots, spare, pairs), special = result
    for i, (zero, owner, far) in assigned.items():
        assert i not in spare and i not in special and owner not in special
        assert spare[owner][0] == slots[zero] and gs[zero] == 0
        spare[i] = slots[zero], bool(pts[i][2] % 2)
        spare[owner] = slots[far], bool(pts[owner][2] % 2)
    for i, (single, j, hole) in moves.items():
        start = j-int(not (pts[i][2] % 2))
        assert start in pairs and pts[start+1] == hole and min(gs[start:start+2]) >= 2
        assert gs[single] == 1 and i not in spare and i not in special
        assert single not in special and min(i, single) not in pairs
        spare[i] = slots[single], single < i
        special[single] = [hole]
    return result


def sheet(word, w, t, objective=terms):
    lead, gs, tail = split(word)
    if w < 2*t+6 or t < 1 or len(gs)+1 < 2*w:
        raise ValueError('Need t >= 1, w >= 2t+6 and at least 2w H sites')
    data = masks(gs)
    off = slide.choose(data, w, t, (len(gs)+1)//(2*w), objective, arity=5)
    return slide.build(lead, gs, tail, *plan(gs, w, t, off, data))


def block(word, w, t):
    return max((trio.block(word, w, t), sheet(word, w, t)), key=lambda p: score(word, p))


def fast(word):
    return improve(word, trio.solve(word))


def improve(word, best, direct=sheet, local=block):
    indices = [i for i, c in enumerate(word) if c == 'H']
    if len(indices) >= 48:
        w = max(10, isqrt(len(indices)))
        best = max((best, direct(word, w, w//5)), key=lambda p: score(word, p))
    a = (max(1, (len(indices)-1).bit_length())-1).bit_length()
    size = 512
    while size <= len(indices):
        w = size >> max(3, a//2)
        t = max(1, min(size >> a, w//4))
        if w >= 2*t+6:
            other = join(word, indices, size, lambda s: local(s, w, t))
            best = max((best, other), key=lambda p: score(word, p))
        size *= 2
    return best


def solve(word):
    """All lengths. The fallback can have an enormous constant. See VACANCY.md."""
    previous = trio.solve(word)
    if not shells.passes(word, score(word, previous)):
        return shells.exact(word)
    path = improve(word, previous)
    if shells.passes(word, score(word, path), (2947, 4000)):
        return path
    return shells.exact(word)


if __name__ == '__main__':
    import sys
    word = sys.argv[1]
    path = solve(word)
    print(score(word, path), path)
