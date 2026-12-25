"""Take a third contact at eligible exchanges. See EXCHANGE_SIDE.md."""

from itertools import chain

import blocked_owner as owner
import cascade
import dense_matches as old
from dense_matches import RATIO, passes, upper
from diagonal import D, F, M, T
import endcap
import exchange
import flag_cycles
from fold import score, split
import lift
import near_slots as side
import shells
import slide
import streak
import vacancy

FIRST, LATER, ALONE, BUSY = range(owner.VERTICAL+1, owner.VERTICAL+5)
# Source, target, fixed start, third-row test.
RULES = (
    (streak.INNER, ALONE, True, False),
    (streak.INNER, owner.END_OTHER, False, False),
    (streak.INNER, owner.END_AFTER, False, True),
    (FIRST, BUSY, True, False),
    (FIRST, exchange.AFTER, True, True),
    (LATER, T, True, False),
    (LATER, BUSY, False, False),
    (LATER, exchange.AFTER, False, True),
)


def masks(gs):
    out = []
    for p, (row, shifts) in enumerate(owner.masks(gs)):
        assert len(row) == FIRST
        ext = [bytearray(len(gs)) for _ in range(4)]
        q = 1-2*p
        for i in range(1, len(gs)-1):
            if row[endcap.FINAL_LONG][i]:
                ext[0 if row[F][i] else 1][i] = 1
            if gs[i] == 1:
                ext[2][i] = row[T][i] and not row[M][i+q]
                ext[3][i] = row[M][i-q] and not row[D][i-q]
        out.append((row+tuple(ext), shifts))
    return out


def events(w, t, n):
    for y in (0, 1):
        u = 2*y-1
        for z in range(2, n-2):
            for x in range(t+4, w-t-4):
                for src, dst, fixed, guard in RULES:
                    test = (lift.bit(y, z, x, w, src),
                            lift.bit(y, z-u, x, w, dst),
                            lift.bit(y, z+u, x, w, side.NEAR+fixed),
                            lift.bit(y, z+2*u, x, w, side.FAR+fixed))
                    if guard:
                        test += (lift.bit(y, z-2*u, x+u, w, vacancy.FREE),)
                    yield (y, z, x, 2), test


def terms(w, t, n):
    yield from owner.terms(w, t, n)
    for _, test in events(w, t, n):
        yield -2, test


def increment(q, i, o):
    """Lower bound on the additional payment in one JOINT_SHEET order."""
    from joint_sheet import spaces
    mu = q.g+q.v
    singles = q.g-q.x-q.v
    f = q.x-i.p
    initial = f-i.j-i.s
    later = i.a-initial
    w = q.x-o.p-o.a
    lone = max(0, o.b-q.v+o.a-o.z)
    fresh = max(0, 2*q.r+q.t-q.g-2*q.v, o.u+lone-singles)
    last = lone-mu*min(lone, w)
    eligible = singles-o.u-mu*w
    near, wide, _, _ = spaces(q, o)
    _, _, far, triple = spaces(q, i)
    both = wide*triple
    fixed = max(both, near*far)
    gain = (i.p-i.j)*(both*last+(fixed-both)*fresh)
    gain += (fixed*initial+both*later)*eligible+later*fixed*o.u
    return gain


def plan(gs, w, t, off, data, log=None):
    n = len(off)//2
    result = cascade.plan(gs, w, t, off, data)
    points, (slots, spare, pairs), special = result
    chosen = []
    for event, test in events(w, t, n):
        if not all(data[a//2 % 2][0][k][v+off[a]] for a, k, v in test):
            continue
        chosen.append((event, test))
        y, z, x, _ = event
        i, j = [v+off[a] for a, _, v in test[:2]]
        q = 1-2*(z % 2)
        k = min(i, i+q)
        assert k not in pairs
        if min(i, i-q) in pairs:
            continue
        # Undo just this physical exchange. Its spare is no longer needed.
        assert points[k+1] == slots[j] and special[j] == [(x, y, z)]
        assert i+q in spare and i not in spare
        points[k+1] = special.pop(j)[0]
        del special[i], special[i+q]
        pairs.add(k)
    return side.plan(gs, w, t, off, data, log,
                     additional=chain(owner.events(w, t, n), chosen), result=result)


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
    g = sum(v > 0 for v in gs)
    ell = sum(v >= 2 for v in gs)
    r = sum(v > 0 and not (i and gs[i-1]) for i, v in enumerate(gs))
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
