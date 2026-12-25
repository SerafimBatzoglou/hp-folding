"""Price the actual deleted stations on a bounded run of unmatched longs."""

from collections import Counter
from fractions import Fraction
from itertools import groupby

import exchange
import guarded
import phase
import shells
import slide
import upstream
from fold import score, split
from overlap import passes
from scales import join

K = 8
P = K+1
WIDTH = P+3
NONE, SHORT, LONG, SWAP = range(4)


def eligible(gs):
    kinds = bytes(min(k, 2) for k in gs)
    return not any(v in kinds for v in (b'\0\2', b'\2\0', b'\2'*(K+1)))


def safe(k, i):
    return (k[i] == 2 and k[i-1] == 2) or (k[i] == 1 and k[i-1] != 0)


def state(a, b, c, x=P):
    """Deletion at x on the first row after the EXCHANGE plan."""
    if a[x] != 2 or not b[x]:
        return NONE
    first = x
    while a[first-1] == 2:
        first -= 1
    assert first > 0
    return decide(first, a[x+1], b, c, x)


def decide(first, after, b, c, x=P):
    initial = first == x
    if b[first] == 1 and not b[first-1]:
        first += 1
    elif b[first] == 2 and b[first-1] != 2 and not c[first] and not c[first-1]:
        first += 1
    # A vacancy and the terminal lift can only cancel the last member.
    if after == 1 and b[x] == 2 and b[x-1] != 2:
        if (not c[x] and not c[x-1]) or (b[x+1] == 2 and safe(c, x)):
            return NONE
    t = x
    while t > first and b[t-1]:
        t -= 1
    if x < first or (x-t) % 2:
        return NONE
    if after == 1:
        return SHORT
    assert after == 2
    if (not initial and b[x] == 1 and b[x+1] == 0
            and (b[x-1] != 2 or c[x-1] == 0)):
        return SWAP
    return LONG


def near(b):
    return b[P] == 0 and b[P+1] != 2


def far(c):
    return 2 not in c[P:P+3]


def sources(i):
    out = Counter()
    for a, na in i.items():
        if a[P] == 2:
            first = P
            while a[first-1] == 2:
                first -= 1
            assert first > 0
            out[first, a[P+1]] += na
    return out


def rates(i, j, k, l):
    """Counts with common row mass t. First three have mass t^3, edges t^4."""
    starts = loss = gain = edges = 0
    flags = sources(i)
    for b, nb in j.items():
        if not b[P]:
            continue
        for c, nc in k.items():
            count = 0
            for (first, after), na in flags.items():
                d = decide(first, after, b, c)
                if d:
                    count += na
                    loss += na*nb*nc*(9 if d == LONG else 7)
                    gain += na*nb*nc*(3 if d == LONG else int(d == SHORT))
            if count:
                starts += count*nb*nc
                if (b[P] == 2 and c[P]) or (b[P-1] == 2 and c[P-1]):
                    for e, ne in l.items():
                        v = state(b, c, e)
                        s = state(b, c, e, P-1)
                        edges += count*nb*nc*ne*((v != NONE)+(s in (LONG, SWAP)))
    return starts, loss, gain, edges


def deletes(i, j, k):
    return sum(na*nb*nc for (first, after), na in sources(i).items() for b, nb in j.items()
               if b[P] for c, nc in k.items() if decide(first, after, b, c))


def price(t, rows, opposite=()):
    """Sum of losses times t^6 for one anchor with independent row choices."""
    i, j, k, l, b, c = rows
    n, loss, gain, edges = rates(i, j, k, l)
    avail = sum(nb for x, nb in b.items() if near(x))*sum(nc for x, nc in c.items() if far(x))
    return (loss*t**3-edges*t**2-gain*avail*t
            -n*sum(deletes(*group) for group in opposite))


def centers(w, t, n, *, full_opposite=False, history=K):
    levels = (0, 1, 2, -1, -2) if full_opposite else (0, 1, 2)
    for y in (0, 1):
        u = 2*y-1
        for z in range(3, n-3):
            for x in range(t+history+5, w-t-history-5):
                def view(h, z0, x0):
                    return slide.row(h, z0), slide.index(h, z0, x0, w)
                rows = tuple(view(y, z-r*u, x) for r in (0, 1, 2, 3, -1, -2))
                other = () if y else tuple(tuple(view(1, level-j, a) for j in levels)
                                           for a, level in ((x, z), (x-1, z), (x, z-1)))
                yield (x, y, z), (rows, other)


def window(seq, i, q, history=K):
    return bytes(seq[i+q*r] for r in range(-history-1, 3))


def choose(gs, w, t, n, trace=None, *, labels=None, objective=price, full_opposite=False,
           history=K):
    """Recompute only the terms involving the next offset. Use integer means."""
    if labels is None:
        labels = (bytes(min(k, 2) for k in gs),)*2
    by_row = [[] for _ in range(2*n)]
    mass, options = {}, {}
    for _, (rows, other) in centers(w, t, n, full_opposite=full_opposite, history=history):
        views = set(rows).union(*other)
        for a in {v[0] for v in views}:
            by_row[a].append((rows, other))
        for a, v in views:
            if (a, v) not in mass:
                seq = labels[a//2 % 2]
                opts = [window(seq, v+s, (-1)**(a//2), history) for s in range(t)]
                options[a, v] = opts
                mass[a, v] = Counter(opts)
    off = []
    for a, terms in enumerate(by_row):
        views = {v for rows, other in terms for v in set(rows).union(*other) if v[0] == a}
        def put(s):
            for v in views:
                mass[v] = {options[v][s]: t}
        def cost():
            return sum(objective(t, [mass[v] for v in rows],
                                 [[mass[v] for v in group] for group in other])
                       for rows, other in terms)
        prior = cost() if trace is not None else None
        values = []
        for s in range(t):
            put(s)
            values.append(cost())
        if trace is not None:
            trace.append((prior, values))
        best = min(range(t), key=values.__getitem__)
        put(best)
        off.append(best)
    return off


def plan(gs, w, t, off, log=None):
    if not eligible(gs):
        raise ValueError('This sheet requires at most eight consecutive longs and no 02 or 20')
    data = exchange.masks(gs)
    return relocate(gs, w, t, off, data, log)


def relocate(gs, w, t, off, data, log=None):
    result = exchange.plan(gs, w, t, off, data)
    pts, (slots, spare, pairs), special = result
    for (x, y, z), (rows, _) in centers(w, t, len(off)//2):
        u, q = 2*y-1, (-1)**z
        i, _, _, _, b, c = (v+off[a] for a, v in rows)
        start = min(i, i+q)
        reserved = data[1-z % 2][0][exchange.M]
        if (start not in pairs or reserved[b] or gs[b-q] != 1 and reserved[b-q]
                or max(gs[c+r*q] for r in range(3)) >= 2):
            continue
        assert pts[start+1] == (x, y, z)
        assert i not in special and i+q not in special
        left, mid, right = upstream.route(gs[i], gs[i+q], slots[i], slots[i+q], u)
        if gs[b-q] == 1:
            assert b-q not in spare and b-q not in special and slots[b-q] == mid
            special[b-q] = [pts[start+1]]
        pts[start+1] = mid
        pairs.remove(start)
        special[i], special[i+q] = left[::q], right[::q]
        if log is not None:
            log.append((x, y, z))
    return result


def sheet(word, w, t):
    head, gs, tail = split(word)
    n = (len(gs)+1)//(2*w) if w else 0
    if t < 1 or w < 2*t+6 or n < 1 or not eligible(gs):
        raise ValueError('Invalid sheet dimensions or gap pattern')
    off = choose(gs, w, t, n)
    return slide.build(head, gs, tail, *plan(gs, w, t, off))


def counts(gs, cyclic=False):
    seq = bytes(min(k, 2) for k in gs)
    h = len(gs)+int(not cyclic)
    if cyclic:
        m = 1+P//len(gs)
        seq = seq*(2*m+1)
        indices = range(m*len(gs), (m+1)*len(gs))
    else:
        seq = bytes([1])*P+seq+bytes([1])*(P+1)
        indices = range(P, P+h)
    return tuple(Counter(window(seq, i, q) for i in indices) for q in (1, -1))


def margin(h, g, ell, r, views):
    z = 0
    both = [rates(a, b, a, b) for a, b in (views, views[::-1])]
    for p, (a, b) in enumerate((views, views[::-1])):
        n, loss, gain, edges = both[p]
        avail = sum(nb for x, nb in b.items() if near(x))*sum(na for x, na in a.items() if far(x))
        m = both[1-p][0]
        z += 2*(loss*h**3-edges*h**2-gain*avail*h)-n*(2*n+m)
    return Fraction(22*g+9*(ell+r)-4*h, 16)-Fraction(z, 4*h**5)


def core(gs, cyclic=False):
    h = len(gs)+int(not cyclic)
    g = sum(k > 0 for k in gs)
    ell = sum(k >= 2 for k in gs)
    r = sum(k > 0 and not ((cyclic or i) and gs[i-1]) for i, k in enumerate(gs))
    return margin(h, g, ell, r, counts(gs, cyclic))


def predictions(gs):
    h = len(gs)+1
    for j in range(9, h.bit_length()):
        size = 1 << j
        yield sum(core(gs[i:i+size-3]) for i in range(0, h-size+1, size))


FAMILIES = [(3, j, 1, 18, 20) for j in range(5)]+[(5, 2, 3, 16, 20)]


def body(d, j):
    return [1, 2, 2, 2, 2, 2]*d+[1, 1, 1, 2]*j+[1]


def mixed(gs):
    """A main body and one or three isolated 121's with pooled spacings."""
    spans = iter(groupby(gs, bool))
    if not gs:
        return False
    for positive, values in spans:
        start = [min(v, 2) for v in values]
        rules = [(s, lo, hi) for d, j, s, lo, hi in FAMILIES if start == body(d, j)]
        if not positive or not rules:
            return False
        s, lo, hi = rules[0]
        runs = [sum(1 for _ in next(spans, (False, ()))[1])]
        for _ in range(s):
            v = next(spans, (True, ()))[1]
            if [min(k, 2) for k in v] != [1, 2, 1]:
                return False
            runs.append(sum(1 for _ in next(spans, (False, ()))[1]))
        if min(runs) < WIDTH-1 or not lo*(s+1) <= sum(runs) <= hi*(s+1):
            return False
    return True


def new_class(word):
    _, gs, _ = split(word)
    if not eligible(gs):
        return False
    if mixed(gs):
        return True
    values = list(predictions(gs))
    return bool(values) and 10000*sum(values) >= (len(gs)+1)*len(values)


def covered(word):
    return new_class(word) or phase.covered(word)


def fast(word):
    best = phase.fast(word)
    if passes(word, score(word, best), (3, 4)) or not eligible(split(word)[1]):
        return best
    ids = [i for i, k in enumerate(word) if k == 'H']
    h = len(ids)
    a = (max(1, (h-1).bit_length())-1).bit_length()
    for j in range(9, h.bit_length()):
        size = 1 << j
        w = size//max(18, 1 << (a//2))
        t = max(1, size >> (a+6))
        if w < 2*t+6:
            continue
        other = join(word, ids, size, lambda part: sheet(part, w, t))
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
