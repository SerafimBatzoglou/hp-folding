"""Use the three-contact relocation in preference to a two-contact exchange."""

from fractions import Fraction

import deletions
import downward
import either
import exchange
from fold import score, split
import guarded
from overlap import passes
import retained
import shells
import slide
import upstream
import windows

HISTORY = downward.HISTORY


def near(v):
    return not v[-3] and v[-2] <= 1


def clear(v):
    return all(x not in (2, 3) for x in v[-3:])


def events(a, b, c, upper, far):
    good = sum(n for v, n in upper.items() if near(v))
    if not good:
        return 0
    good *= sum(n for v, n in far.items() if clear(v))
    if not good:
        return 0
    flags = windows.inventory(a)
    return good*sum(i*j*k for y, j in b.items() if y[-3] == 1 for z, k in c.items()
                    for f, i in flags.items() if windows.classify(f, y, z)
                    in (windows.SWAP, windows.OPTIONAL))


def price(t, rows, opposite=()):
    a, b, c, _, upper, far = rows
    return either.price(t, rows, opposite)-2*t**5*events(a, b, c, upper, far)


def margin(h, g, ell, r, views):
    gain = sum(events(a, b, a, b, a) for a, b in (views, views[::-1]))
    return downward.margin(h, g, ell, r, views)+Fraction(gain, 2*h**4)


def predictions(gs, history=HISTORY):
    return windows.predictions(gs, evaluate=margin, history=history)


def plan(gs, w, t, off, data, log=None, *, history=HISTORY):
    result = downward.plan(gs, w, t, off, data, history=history)
    pts, (slots, spare, pairs), special = result
    labels = windows.labels(gs, data)
    for p, (rows, _) in deletions.centers(w, t, len(off)//2, history=history):
        x, y, z = p
        u, q = 2*y-1, (-1)**z
        i, j, _, _, h, _ = (v+off[a] for a, v in rows)
        if gs[i] < 2 or gs[i+q] < 2 or gs[j] != 1:
            continue

        def view(row, v):
            return deletions.window(labels[row//2 % 2], v+off[row], (-1)**(row//2), history)

        if not near(view(*rows[4])) or not clear(view(*rows[5])):
            continue
        kind = windows.classify(windows.feature(view(*rows[0])), view(*rows[1]), view(*rows[2]))
        if kind not in (windows.SWAP, windows.OPTIONAL):
            continue
        mid = max(i, i+q)
        assert pts[mid] == slots[j] and special[j] == [p]
        assert i in special and i+q in special and j not in spare
        assert min(i, i+q) not in pairs
        del special[j]
        left, pts[mid], right = upstream.route(gs[i], gs[i+q], slots[i], slots[i+q], u)
        special[i], special[i+q] = left[::q], right[::q]
        if gs[h-q] == 1:
            assert h-q not in spare and h-q not in special and slots[h-q] == pts[mid]
            special[h-q] = [p]
        if log is not None:
            log.append(p)
    return result


def sheet(word, w, t, data=None, *, history=HISTORY):
    lead, gs, tail = split(word)
    n = (len(gs)+1)//(2*w) if w else 0
    if t < 1 or w < 2*t+6 or n < 1 or history < windows.K:
        raise ValueError('Invalid sheet dimensions')
    if data is None:
        data = exchange.masks(gs)
    off = downward.choose(gs, w, t, n, data, history=history, objective=price)
    return slide.build(lead, gs, tail, *plan(gs, w, t, off, data, history=history))


def family(gs):
    i = 0
    while i < len(gs):
        if gs[i] != 1:
            return False
        start = i+1
        i = start
        while i < len(gs) and gs[i] >= 2:
            i += 1
        t, rem = divmod(i-start-26, 7)
        if rem or t < 0:
            return False
        j = i+1
        while j < len(gs) and not gs[j]:
            j += 1
        d = j-i-1
        if d not in (1, 5):
            return False
        for _ in range((60+18*t)//(1+d)):
            if i+d >= len(gs) or gs[i] != 1 or any(gs[i+1:i+d+1]):
                return False
            i += d+1
    return bool(i)


def block(word, w, t, data):
    path = sheet(word, w, t, data)
    if all(q >= 2 for q in split(word)[1]) and word.count('H') >= 473:
        return max((path, retained.guarded(word)), key=lambda p: score(word, p))
    return path


def new_class(word):
    gs = split(word)[1]
    if family(gs):
        return True
    values = list(predictions(gs))
    return bool(values) and 10000*sum(values) >= (len(gs)+1)*len(values)


def covered(word):
    return downward.covered(word) or new_class(word)


def fast(word):
    best = downward.fast(word)
    if word.count('H') < 512 or passes(word, score(word, best), (3, 4)):
        return best
    return windows.improve(word, best, block)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, guarded.RATIO):
        return path
    return shells.exact(word)
