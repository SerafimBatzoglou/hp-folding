"""A short under unknown upper repairs earns a contact in either phase."""

from fractions import Fraction
from re import match

import deletions
import exchange
from fold import score, split
import guarded
from overlap import passes
import refill
import shadow
import shells
import signed_rows
import slide
import windows

HISTORY = 18
GROUP = '22121121121121211'
BLOCK = '2'*141+'12'*53+'10'+'100000'*18+GROUP


def streak(v):
    return v[-1] in (windows.D, windows.MATCH) and all(c == windows.D for c in v[1:-1])


def events(a, b, c, upper):
    sources = {v: n for v, n in a.items() if v[-3:-1] == bytes([2, 1]) and all(v[1:-1])}
    high = sum(n for v, n in upper.items() if streak(v))
    if not sources or not high:
        return 0
    return high*windows.rates(sources, b, c, extra=True)[7]


def price(t, rows, opposite=()):
    a, b, c, d, upper, far = rows
    return shadow.price(t, rows, opposite)-2*t**6*events(a, b, c, upper)


def margin(h, g, ell, r, views):
    added = sum(events(a, b, a, b) for a, b in (views, views[::-1]))
    return shadow.margin(h, g, ell, r, views)+Fraction(added, 2*h**3)


def predictions(gs, history=HISTORY):
    return windows.predictions(gs, evaluate=margin, history=history)


def plan(gs, w, t, off, data, log=None, *, history=HISTORY, before=None):
    result = refill.plan(gs, w, t, off, data, history=history)
    pts, (slots, spare, pairs), special = result
    labels = windows.labels(gs, data)
    avoid = before(result, labels) if before else ()
    for (x, y, z), (rows, _) in deletions.centers(w, t, len(off)//2, history=history):
        q, u = (-1)**z, 2*y-1
        i = rows[0][1]+off[rows[0][0]]
        if gs[i+q] != 1 or gs[i] < 2:
            continue

        def read(row, v):
            p = row//2 % 2
            return deletions.window(labels[p], v+off[row], 1-2*p, history)
        if not streak(read(*rows[4])):
            continue
        a = read(*rows[0])
        if not all(a[1:-1]) or windows.classify(windows.feature(a), read(*rows[1]),
                                                read(*rows[2])) != windows.SHORT:
            continue
        hole = (x-u, y, z+u)
        if (x, y, z) in avoid or hole in avoid:
            continue
        start = min(i, i+q)
        assert start in pairs and pts[start+1] == (x, y, z)
        j = rows[4][1]+off[rows[4][0]]-q
        second = min(j, j-q)
        if second not in pairs and pts[second+1] == hole:
            # Upper zero starts. Keep the short and count its vertical edge.
            if log is not None:
                log.append(((x, y, z), 'edge'))
            continue
        # Upper one starts. A single diverted here by relocation has priority
        # only if we keep that relocation. Revert it to the ordinary pair.
        kind = 'fill'
        far = rows[5][1]+off[rows[5][0]]+2*q
        if special.get(far) == [hole]:
            assert second not in pairs and j in special and j-q in special
            assert gs[far] == 1 and far not in spare
            del special[far], special[j], special[j-q]
            pairs.add(second)
            pts[second+1] = hole
            kind = 'revert'
        assert i not in spare and i not in special and i+q not in special
        pairs.remove(start)
        spare[i] = slots[i+q], q < 0
        special[i+q] = [hole]
        if log is not None:
            log.append(((x, y, z), kind))
    return result


def sheet(word, w, t, data=None, *, history=HISTORY):
    lead, gs, tail = split(word)
    n = (len(gs)+1)//(2*w) if w else 0
    if t < 1 or w < 2*t+6 or n < 1 or history < windows.K:
        raise ValueError('Invalid sheet dimensions')
    if data is None:
        data = exchange.masks(gs)
    off = deletions.choose(gs, w, t, n, labels=windows.labels(gs, data), objective=price,
                           full_opposite=True, history=history)
    return slide.build(lead, gs, tail, *plan(gs, w, t, off, data, history=history))


def family(gs):
    s = ''.join(str(min(q, 2)) for q in gs)
    if len(s) % 875:
        return False
    for i in range(0, len(s), 875):
        part = s[i:i+875]
        remaining = {BLOCK: 1, GROUP: 6, '2': 6}
        for _ in range(13):
            hit = match('('+BLOCK+'|'+GROUP+'|2)0{23,}', part)
            if not hit or not remaining[hit[1]]:
                return False
            remaining[hit[1]] -= 1
            part = part[hit.end():]
        if part:
            return False
    return bool(s)


def new_class(word):
    gs = split(word)[1]
    if family(gs):
        return True
    values = list(predictions(gs))
    return bool(values) and 10000*sum(values) >= (len(gs)+1)*len(values)


def covered(word):
    return new_class(word) or signed_rows.covered(word)


def fast(word):
    best = signed_rows.fast(word)
    if word.count('H') < 512 or passes(word, score(word, best), (3, 4)):
        return best
    return windows.improve(word, best, sheet)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, guarded.RATIO):
        return path
    return shells.exact(word)
