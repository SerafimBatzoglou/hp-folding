"""Use the surplus of longer even streaks. See EVEN_STREAKS.md."""

import cascade
from diagonal import D, M, F, T
import exchange_side as old
from exchange_side import RATIO, passes, upper, plan
import flag_cycles
from fold import score, split
import lift
import shells
import slide
import vacancy


# Index each event by the last request of its streak. I starts a miss run,
# L follows an ordinary transverse success, C follows a cancellation.
# Interior endings need a free target successor. Final endings must avoid
# a possible CASCADE transfer.
BASE = old.BUSY+1
EVENS = tuple(range(2, 17, 2))
SOURCES = ('I', 'L', 'C')
TARGETS = ('Y', 'F', 'L', 'T', 'C')
OPTIONS = (
    ('I', 'Y', None), ('I', 'F', False), ('L', 'L', None),
    ('C', 'T', None), ('C', 'C', True),
)


def source(k, how, inside):
    return BASE+16*EVENS.index(k)+2*SOURCES.index(how)+inside


def target(k, how, inside):
    return BASE+16*EVENS.index(k)+6+2*TARGETS.index(how)+inside


def masks(gs):
    n = len(gs)
    out = []
    for p, (row, shifts) in enumerate(old.masks(gs)):
        assert len(row) == BASE
        row += tuple(bytearray(n) for _ in range(16*len(EVENS)))
        q = 1-2*p
        d, m, f, fresh, safe = (row[h] for h in (D, M, F, T, vacancy.SAFE))
        for i in range(1, n-1):
            for k in EVENS:
                a = i-(k-1)*q
                prev = a-q
                if not 0 <= prev < n:
                    break
                window = range(a, i+q, q)
                inside = bool(d[i+q])
                if all(d[h] for h in window):
                    row[source(k, 'I' if f[a] else 'L', inside)][i] = 1
                    if f[prev]:
                        row[source(k, 'C', inside)][i] = 1
                if not all(m[h] for h in window) or not safe[i]:
                    continue
                # Potential transfer needs a strictly longer target D run
                # ending at i with single successor. The cost here is omitted.
                blocked = (k < 8 and gs[i+q] == 1 and d[prev]
                           and all(d[h] for h in window))
                for internal in (False, True):
                    if internal and (gs[i] != 1 or m[i+q]):
                        continue
                    if not internal and blocked:
                        continue
                    if safe[a]:
                        row[target(k, 'Y', internal)][i] = 1
                    if f[a]:
                        row[target(k, 'F', internal)][i] = 1
                    if not m[prev]:
                        row[target(k, 'L', internal)][i] = 1
                    if fresh[prev]:
                        row[target(k, 'T', internal)][i] = 1
                    if f[prev] and (k != 2 or internal or not d[a]):
                        row[target(k, 'C', internal)][i] = 1
        out.append((row, shifts))
    return out


def rules(k):
    for src, dst, guard in OPTIONS:
        if k == 2 and src != 'C':
            continue
        for inside in (False, True):
            if k == 4 and src == 'I' and dst == 'Y' and not inside:
                continue
            yield source(k, src, inside), target(k, dst, inside), guard


def events(w, t, n):
    band = slide.band(w, t)
    for y in (0, 1):
        u = 2*y-1
        for z in range(2, n-2):
            for x in band:
                if x-u not in band:
                    continue
                for k in EVENS:
                    if x+k*u not in band:
                        break
                    for src, dst, guard in rules(k):
                        event = (lift.bit(y, z, x, w, src), lift.bit(y, z-u, x, w, dst))
                        if guard is not None:
                            bit = lift.FREE if guard else M
                            a = x+(k if guard else k-1)*u
                            event += (lift.bit(y, z-2*u, a, w, bit),)
                        yield (y, z, x, k), event


def terms(w, t, n):
    yield from old.terms(w, t, n)
    for (y, z, x, k), event in events(w, t, n):
        yield -5, event


def sheet(word, w, t):
    head, gs, tail = split(word)
    n = (len(gs)+1)//(2*w) if w else 0
    if t < 1 or w < 2*t+6 or n < 1:
        raise ValueError('Need t >= 1, w >= 2t+6 and at least 2w H sites')
    data = masks(gs)
    off = slide.choose(data, w, t, n, terms, arity=5)
    return slide.build(head, gs, tail, *plan(gs, w, t, off, data))


def addition(counts, h):
    from fractions import Fraction
    result = 0
    for a, b in (counts, counts[::-1]):
        for k in EVENS:
            for src, dst, guard in rules(k):
                z = h if guard is None else a[lift.FREE if guard else M]
                result += a[src]*b[dst]*z
    return Fraction(5*result, 4*h*h)


def core(gs):
    h = len(gs)+1
    counts = [[sum(row) for row in flags] for flags, _ in masks(gs)]
    g = sum(v > 0 for v in gs)
    ell = sum(v >= 2 for v in gs)
    r = sum(v > 0 and not (i and gs[i-1]) for i, v in enumerate(gs))
    return cascade.margin(counts, h, g, r, ell, old.terms)+addition(counts, h)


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
