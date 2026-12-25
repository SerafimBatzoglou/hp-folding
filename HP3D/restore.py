"""Two compatible credits for surviving long-single repairs on FCC sheets."""

from fractions import Fraction

import deletions
import exchange
from fold import score, split
import guarded
from overlap import passes
import shells
import slide
import windows
from windows import K, D, ONE, FREE, MATCH, SHORT


def initial(v):
    return v[-2] == D and v[-3] != D and v[-1] in (D, MATCH)


def unclaimed(v):
    return v[-2] not in (D, FREE) or v[-1] != ONE


def holes(b, c):
    vacancy = sum(n for v, n in b.items() if initial(v))
    open_ = sum(n for v, n in c.items() if unclaimed(v))
    return vacancy*open_


def active(t, values, b, c):
    return values[0]*t**2-values[7]*holes(b, c)


def raw(t, values, b, c):
    near = sum(n for v, n in b.items() if not v[-3] and v[-2] <= ONE)
    far = sum(n for v, n in c.items() if all(k not in (D, MATCH) for k in v[-3:]))
    moved, starts, shared = values[6:]
    return (windows.raw(t, values[:6], b, c)-2*moved*(t*t-near*far)
            -2*(7*starts*t-shared-moved)*holes(b, c))


def price(t, rows, opposite=()):
    a, b, c, d, upper, far = rows
    v = windows.rates(a, b, c, d, extra=True)
    other = sum(active(t, windows.rates(*g[:3], extra=True), *g[3:]) for g in opposite)
    return raw(t, v, upper, far)*t**4-2*active(t, v, upper, far)*other


def margin(h, g, ell, r, views):
    both = [windows.rates(a, b, a, b, extra=True) for a, b in (views, views[::-1])]
    counts = [active(h, v, b, a) for v, (a, b) in zip(both, (views, views[::-1]))]
    z = 0
    for p, (a, b) in enumerate((views, views[::-1])):
        n, other = counts[p], counts[1-p]
        z += raw(h, both[p], b, a)*h**4-n*(2*n+other)
    return Fraction(22*g+9*(ell+r)-4*h, 16)-Fraction(z, 4*h**9)


def plan(gs, w, t, off, data, log=None, *, history=K, additional=None):
    result = deletions.relocate(gs, w, t, off, data)
    pts, (slots, spare, pairs), special = result
    labels = windows.labels(gs, data)
    for (x, y, z), (rows, _) in deletions.centers(w, t, len(off)//2, history=history):
        q, u = (-1)**z, 2*y-1
        i = rows[0][1]+off[rows[0][0]]
        start = min(i, i+q)
        if start not in pairs or gs[i+q] != 1:
            continue
        def view(row, v):
            p = row//2 % 2
            return deletions.window(labels[p], v+off[row], 1-2*p, history)
        upper, far = view(*rows[4]), view(*rows[5])
        original = initial(upper) and unclaimed(far)
        if not original and additional is None:
            continue
        a, b, c = (view(*row) for row in rows[:3])
        if not original and not additional(a, upper, far):
            continue
        if windows.classify(windows.feature(a), b, c) != SHORT:
            continue
        assert pts[start+1] == (x, y, z)
        assert i not in spare and i not in special and i+q not in special
        pairs.remove(start)
        spare[i] = slots[i+q], q < 0
        special[i+q] = [(x-u, y, z+u)]
        if log is not None:
            log.append((x, y, z))
    return result


def sheet(word, w, t, data=None, *, history=K):
    head, gs, tail = split(word)
    n = (len(gs)+1)//(2*w) if w else 0
    if t < 1 or w < 2*t+6 or n < 1 or history < K:
        raise ValueError('Invalid sheet dimensions')
    if data is None:
        data = exchange.masks(gs)
    off = deletions.choose(gs, w, t, n, labels=windows.labels(gs, data), objective=price,
                           full_opposite=True, history=history)
    return slide.build(head, gs, tail, *plan(gs, w, t, off, data, history=history))


def core(gs, data=None):
    return windows.core(gs, data, evaluate=margin)


def predictions(gs):
    return windows.predictions(gs, evaluate=margin)


S, T = '122222', '121'+'0'*11


def mixed(gs):
    if not gs:
        return False
    s = ''.join(str(min(k, 2)) for k in gs)
    i = 0
    while i < len(s):
        j = i
        while s.startswith(S, i):
            i += len(S)
        k = (i-j)//len(S)
        if not k or not s.startswith(T*k, i):
            return False
        i += k*len(T)
    return True


def new_class(word):
    _, gs, _ = split(word)
    if mixed(gs):
        return True
    values = list(predictions(gs))
    return bool(values) and 10000*sum(values) >= (len(gs)+1)*len(values)


def covered(word):
    return windows.covered(word) or new_class(word)


def block(word, w, t, data, *, history=K):
    import lookahead
    path = sheet(word, w, t, data, history=history)
    if 'HH' not in word and word.count('H') >= 369:
        return max((path, lookahead.guarded(word)), key=lambda p: score(word, p))
    return path


def fast(word):
    best = windows.fast(word)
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
