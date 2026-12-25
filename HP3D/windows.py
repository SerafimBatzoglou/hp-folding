"""A bounded-window cost for arbitrary strings with matching labels inherited at cuts."""

from collections import Counter
from fractions import Fraction
from itertools import groupby

import deletions
import exchange
import guarded
import shells
import slide
import vacancy
from deletions import P, K, NONE, SHORT, LONG, SWAP
from fold import score, split
from overlap import passes
from scales import join

FREE, ONE, D, MATCH, LOCK, LEFT, RIGHT = range(7)
OPTIONAL, HEAD, TAIL, HEAD_PAIR, TAIL_PAIR = range(4, 9)
# Every entry uses doubled charges. OPTIONAL is an exchange controlled by the upper row.
LOSS = (0, 14, 18, 14, 18, 18, 9, 18, 9)
GAIN = (0, 2, 6, 0, 0, 0, 0, 0, 0)
TYPES = {'222221222221222221': (33, 41), '22222122222122222222221': (51, 63)}


def labels(gs, data):
    result = []
    for bits, shifts in data:
        def flag(i, v):
            if v >= 2:
                return MATCH if shifts[i] else D
            if v == 1:
                return ONE
            if not bits[exchange.M][i]:
                return FREE
            if bits[vacancy.BEFORE][i]:
                return LEFT
            if bits[vacancy.AFTER][i]:
                return RIGHT
            return LOCK
        result.append(bytes(flag(i, v) for i, v in enumerate(gs)))
    return tuple(result)


def restrict(data, lo, hi):
    return [(tuple(b[lo:hi] for b in bits), shifts[lo:hi]) for bits, shifts in data]


def safe(c, x):
    return (c[x] == MATCH or c[x] == D and c[x-1] == D
            or c[x] == ONE and c[x-1] != FREE)


def service(b, c, h):
    if b[h] == LEFT:
        return c[h-1] == FREE
    if b[h] == RIGHT:
        return c[h+1] == FREE
    return b[h] == D and b[h-1] != D and c[h] == c[h-1] == FREE


def feature(a, x=None):
    # Effective number of preceding D's, capped by the available history.
    if x is None:
        x = len(a)-3
    if a[x] != D:
        return None
    length = 0
    while x > length and a[x-length-1] == D:
        length += 1
    return length, a[x+1], a[x+2]


def classify(f, b, c, x=None):
    history = len(b)-4
    if x is None:
        x = history+1
    if f is None or not b[x]:
        return NONE
    depth, after, following = f
    if depth >= history and all(b[x-history:x]):
        if x == history:
            return HEAD
        continued = depth > history and b[0] != FREE
        two = after == following == D and all(b[x+1:x+3])
        if two:
            return TAIL_PAIR if continued else HEAD_PAIR
        return TAIL if continued else HEAD
    # Scan backward through the current streak. A success stops the scan.
    z = x
    while z > x-depth and b[z-1]:
        z -= 1
    if z == x-depth:
        assert z > 0
        if (b[z] == ONE and not b[z-1]) or service(b, c, z):
            z += 1
    if (x-z) % 2:
        return NONE
    if after != D and service(b, c, x):
        return NONE
    if after == ONE:
        if b[x] == D and b[x-1] != D and b[x+1] in (D, MATCH) and safe(c, x):
            return NONE
        return SHORT
    assert after in (D, MATCH)
    if after == D and b[x] >= LOCK and not b[x+1] and not c[x-1]:
        return NONE
    if b[x] == ONE and (b[x-1] != D or not c[x-1]):
        if after == MATCH:
            return OPTIONAL
        if depth and not b[x+1]:
            return SWAP
    return LONG


def inventory(i):
    flags = Counter()
    for a, n in i.items():
        key = feature(a)
        if key:
            flags[key] += n
    return flags


def rates(i, j, k, l=None, *, extra=False):
    """Triple counts, plus joint edge counts if a fourth row was supplied."""
    flags = inventory(i)
    fixed = loss = gain = alt = long_pair = edges = 0
    moved = shorts = shared = 0
    if not flags:
        return (0,)*(9 if extra else 6)
    for b, nb in j.items():
        if not b[-3]:
            continue
        first, prev = feature(b), feature(b, len(b)-4)
        for c, nc in k.items():
            count = short = 0
            for key, na in flags.items():
                d = classify(key, b, c)
                if NONE < d <= OPTIONAL:
                    count += na
                if extra and d == SHORT:
                    short += na
                if l is not None and d:
                    scale = na*nb*nc
                    loss += scale*LOSS[d]
                    gain += scale*GAIN[d]
                    if d == OPTIONAL:
                        alt += 4*scale
                    if d >= HEAD_PAIR:
                        long_pair += 3*scale
            if count:
                fixed += count*nb*nc
                shorts += short*nb*nc
                if l is not None and (first and c[-3] or prev and c[-4]):
                    for e, ne in l.items():
                        v = classify(first, c, e)
                        s = classify(prev, c, e, len(c)-4)
                        joint = (NONE < v <= OPTIONAL)+(LONG <= s <= OPTIONAL)
                        edges += count*nb*nc*ne*joint
                        if short:
                            moved += short*nb*nc*ne*((v == SHORT)+(s == SHORT))
                            shared += short*nb*nc*ne*joint
    values = fixed, loss, gain, alt, long_pair, edges
    return values+(moved, shorts, shared) if extra else values


def raw(t, values, b, c):
    _, loss, gain, alt, long_pair, edges = values
    near = sum(n for v, n in b.items() if not v[-3] and v[-2] <= ONE)
    far = sum(n for v, n in c.items() if all(k not in (D, MATCH) for k in v[-3:]))
    clear = sum(n for v, n in b.items() if v[-3] != D)
    near2 = sum(n for v, n in b.items() if v[-3] == v[-2] == FREE and v[-1] <= ONE)
    far2 = sum(n for v, n in c.items() if v[-1] == FREE and
               all(k not in (D, MATCH) for k in v[-3:-1]))
    return (loss*t**3-2*edges*t**2-gain*near*far*t-alt*clear*t**2-long_pair*near2*far2*t)


def price(t, rows, opposite=()):
    a, b, c, d, upper, far = rows
    v = rates(a, b, c, d)
    return raw(t, v, upper, far)-2*v[0]*sum(rates(*g)[0] for g in opposite)


def sheet(word, w, t, data=None):
    head, gs, tail = split(word)
    n = (len(gs)+1)//(2*w) if w else 0
    if t < 1 or w < 2*t+6 or n < 1:
        raise ValueError('Invalid sheet dimensions')
    if data is None:
        data = exchange.masks(gs)
    off = deletions.choose(gs, w, t, n, labels=labels(gs, data), objective=price)
    plan = deletions.relocate(gs, w, t, off, data)
    return slide.build(head, gs, tail, *plan)


def margin(h, g, ell, r, views):
    both = [rates(a, b, a, b) for a, b in (views, views[::-1])]
    z = 0
    for p, (a, b) in enumerate((views, views[::-1])):
        n, other = both[p][0], both[1-p][0]
        z += raw(h, both[p], b, a)-n*(2*n+other)
    return Fraction(22*g+9*(ell+r)-4*h, 16)-Fraction(z, 4*h**5)


def core(gs, data=None, *, evaluate=margin, history=K):
    h = len(gs)+1
    g = sum(k > 0 for k in gs)
    ell = sum(k >= 2 for k in gs)
    r = sum(k > 0 and not (i and gs[i-1]) for i, k in enumerate(gs))
    if data is None:
        data = exchange.masks(gs)
    views = []
    for p, row in enumerate(labels(gs, data)):
        left = history+1
        seq = bytes([ONE])*left+row+bytes([ONE])*(left+1)
        views.append(Counter(deletions.window(seq, i, 1-2*p, history)
                             for i in range(left, left+h)))
    return evaluate(h, g, ell, r, views)


def predictions(gs, *, evaluate=margin, history=K):
    h = len(gs)+1
    if h < 512:
        return
    data = exchange.masks(gs)
    for j in range(9, h.bit_length()):
        size = 1 << j
        yield sum(core(gs[i:i+size-3], restrict(data, i, i+size-3), evaluate=evaluate,
                       history=history)
                  for i in range(0, h-size+1, size))


def mixed(gs):
    if not gs:
        return False
    runs = iter(groupby(gs, bool))
    for pos, body in runs:
        name = ''.join(str(min(k, 2)) for k in body)
        if not pos or name not in TYPES:
            return False
        a = sum(1 for _ in next(runs, (False, ()))[1])
        if [min(k, 2) for k in next(runs, (True, ()))[1]] != [1, 2, 1]:
            return False
        b = sum(1 for _ in next(runs, (False, ()))[1])
        lo, hi = TYPES[name]
        if min(a, b) < 12 or not lo <= a+b <= hi:
            return False
    return True


def new_class(word):
    _, gs, _ = split(word)
    if mixed(gs):
        return True
    values = list(predictions(gs))
    return bool(values) and 10000*sum(values) >= (len(gs)+1)*len(values)


def covered(word):
    return deletions.covered(word) or new_class(word)


def fast(word):
    best = deletions.fast(word)
    gs = split(word)[1]
    if passes(word, score(word, best), (3, 4)) or len(gs) < 511 or deletions.eligible(gs):
        return best
    return improve(word, best)


def improve(word, best, fold=sheet):
    gs = split(word)[1]
    ids = [i for i, k in enumerate(word) if k == 'H']
    data = exchange.masks(gs)
    h = len(ids)
    a = (max(1, (h-1).bit_length())-1).bit_length()
    for j in range(9, h.bit_length()):
        size = 1 << j
        w = size//max(18, 1 << (a//2))
        t = max(1, size >> (a+6))
        if w < 2*t+6:
            continue
        starts = iter(range(0, h-size+1, size))
        def build(part):
            start = next(starts)
            return fold(part, w, t, restrict(data, start, start+size-3))
        other = join(word, ids, size, build)
        best = max((best, other), key=lambda path: score(word, path))
        if passes(word, score(word, best), (3, 4)):
            break
    return best


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, guarded.RATIO):
        return path
    return shells.exact(word)
