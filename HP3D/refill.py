"""Find further empty stations after a free target resets the pairing phase."""

from fractions import Fraction

import cross_slab
import deletions
import exchange
from fold import score, split
import guarded
import horizon
import lookahead
from overlap import passes
import restore
import ripple
import shells
import slide
import windows
from windows import D, FREE, MATCH, ONE

HISTORY = horizon.HISTORY


def span(a):
    """Odd length of the reserved suffix ending at the single, or zero."""
    if a[-3] != D or a[-2] != ONE:
        return 0
    for length in range(2, len(a)-3):
        if a[-2-length] == FREE:
            return length if length % 2 else 0
    return 0


def continuous(upper, length):
    return upper[-1] in (D, MATCH) and upper[-length-2:-1] == bytes([D])*(length+1)


def clear(far):
    return far[-2] != FREE or far[-1] != ONE


def additional(a, upper, far):
    length = span(a)
    return length and continuous(upper, length) and clear(far)


def correction(a, b, c, d, upper, far):
    """Extra restorations (five rows) and their old incident credits (six)."""
    cap = sum(n for v, n in far.items() if clear(v))
    if not cap:
        return 0, 0
    weighted = {}
    counts = {}
    for key, n in a.items():
        length = span(key)
        if not length:
            continue
        if length not in counts:
            counts[length] = sum(m for v, m in upper.items() if continuous(v, length))
        if counts[length]:
            weighted[key] = n*counts[length]
    if not weighted:
        return 0, 0
    v = windows.rates(weighted, b, c, d, extra=True)
    return cap*v[7], cap*(v[6]+v[8])


def active(t, a, b, c, upper, far):
    v = windows.rates(a, b, c, extra=True)
    return restore.active(t, v, upper, far)-correction(a, b, c, None, upper, far)[0]


def rates(t, a, b, c, d, upper, far):
    v = windows.rates(a, b, c, d, extra=True)
    count, edges = correction(a, b, c, d, upper, far)
    raw = restore.raw(t, v, upper, far)-2*(7*count*t-edges)
    return raw, restore.active(t, v, upper, far)-count


def price(t, rows, opposite=()):
    raw, count = rates(t, *rows)
    return raw*t**4-2*count*sum(active(t, *row) for row in opposite)


def margin(h, g, ell, r, views):
    (x, n), (y, m) = [rates(h, a, b, a, b, b, a) for a, b in (views, views[::-1])]
    z = (x+y)*h**4-2*(m*m+m*n+n*n)
    return Fraction(22*g+9*(ell+r)-4*h, 16)-Fraction(z, 4*h**9)


def predictions(gs, history=HISTORY):
    return windows.predictions(gs, evaluate=margin, history=history)


def plan(gs, w, t, off, data, log=None, *, history=HISTORY):
    return restore.plan(gs, w, t, off, data, log, history=history, additional=additional)


def sheet(word, w, t, data=None, *, history=HISTORY):
    head, gs, tail = split(word)
    n = (len(gs)+1)//(2*w) if w else 0
    if t < 1 or w < 2*t+6 or n < 1 or history < windows.K:
        raise ValueError('Invalid sheet dimensions')
    if data is None:
        data = exchange.masks(gs)
    off = deletions.choose(gs, w, t, n, labels=windows.labels(gs, data), objective=price,
                           full_opposite=True, history=history)
    return slide.build(head, gs, tail, *plan(gs, w, t, off, data, history=history))


def mixed(gs):
    """One group of a longs between singles, then b groups of 121."""
    s = ''.join(str(min(t, 2)) for t in gs)
    i = 0
    while i < len(gs):
        b = zeros = 0
        while True:
            if i == len(s) or s[i] != '1':
                return False
            j = i+1
            while j < len(s) and s[j] == '2':
                j += 1
            count = j-i-1
            if not b:
                a = count
                if a < 16:
                    return False
            elif count >= 16:
                break
            elif count != 1:
                return False
            if j == len(s) or s[j] != '1':
                return False
            i = j+1
            while i < len(s) and s[i] == '0':
                i += 1
            if i-j-1 < 17:
                return False
            zeros += i-j-1
            b += 1
            if i == len(s):
                break
        if not 2*(b-1) <= a <= 7*(b-1) or not 20*b <= zeros <= 21*b:
            return False
    return bool(gs)


def new_class(word):
    _, gs, _ = split(word)
    if mixed(gs):
        return True
    values = list(predictions(gs))
    return bool(values) and 10000*sum(values) >= (len(gs)+1)*len(values)


def covered(word):
    return ripple.covered(word) or new_class(word)


def block(word, w, t, data):
    paths = [sheet(word, w, t, data), cross_slab.slab(word)]
    if 'HH' not in word and word.count('H') >= 369:
        paths.append(lookahead.guarded(word))
    return max(paths, key=lambda p: score(word, p))


def fast(word):
    best = ripple.fast(word)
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
