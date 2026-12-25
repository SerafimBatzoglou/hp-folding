"""Earn shared edges even when a stretch of misses has unknown pairing phase."""

from fractions import Fraction
from re import fullmatch

import deletions
import exchange
from fold import score, split
import guarded
from overlap import passes
import refill
import retained
import ripple
import shells
import slide
import windows

HISTORY = refill.HISTORY


def selected(row, source, left=1, right=None):
    if source:
        return {key: n for key, n in row.items() if all(x == windows.D for x in key[left:right])}
    return {key: n for key, n in row.items() if all(key[left:right])}


def both(a, b, left=1):
    return sum(selected(a, True, left).values())*sum(selected(b, False, left).values())


def same(t, a, b, c, d, upper, far):
    # Anchor a known deletion over a choice of two starts on b.
    known = refill.active(t, a, selected(b, True, 0, -1), selected(c, False, 0, -1),
                          upper, far)
    # The lower known deletion must allow a skew discount.
    sources = sum(selected(a, True).values())
    lower = windows.rates(selected(b, False), c, d, extra=True)
    fixed = sources*(lower[0]-lower[7])
    # Unknown above unknown. Each edge can support two tests.
    pair = sources*both(b, c, 0)
    return 2*known*t+2*fixed*t**2+pair*t**3


def price(t, rows, opposite=()):
    cost = refill.price(t, rows, opposite)-same(t, *rows)*t**4
    if opposite:
        a, b, c, _, upper, far = rows
        x, y, z, v, w = opposite[0]
        here, there = both(a, b), both(x, y)
        n = refill.active(t, a, b, c, upper, far)
        m = refill.active(t, x, y, z, v, w)
        cost -= 2*(n*there+m*here)*t**3+here*both(x, y, 0)*t**6
    return cost


def margin(h, g, ell, r, views):
    old = refill.margin(h, g, ell, r, views)
    gain = 0
    for a, b in (views, views[::-1]):
        n = refill.active(h, a, b, a, b, a)
        gain += 2*same(h, a, b, a, b, b, a)*h**4
        gain += both(a, b)*(4*h**3*n+h**6*both(a, b, 0))
    return old+Fraction(gain, 8*h**9)


def predictions(gs, history=HISTORY):
    return windows.predictions(gs, evaluate=margin, history=history)


def sheet(word, w, t, data=None, *, history=HISTORY):
    head, gs, tail = split(word)
    n = (len(gs)+1)//(2*w) if w else 0
    if t < 1 or w < 2*t+6 or n < 1 or history < windows.K:
        raise ValueError('Invalid sheet dimensions')
    if data is None:
        data = exchange.masks(gs)
    off = deletions.choose(gs, w, t, n, labels=windows.labels(gs, data), objective=price,
                           full_opposite=True, history=history)
    return slide.build(head, gs, tail, *refill.plan(gs, w, t, off, data, history=history))


def block(word, w, t, data):
    paths = [sheet(word, w, t, data)]
    paths.extend(ripple.slab(word, k, True) for k in (4, 5))
    if word.count('H') >= 473:
        paths.append(retained.guarded(word))
    return max(paths, key=lambda p: score(word, p))


def separated(gs):
    """Positive groups have a single at each end and one or at least 15 longs."""
    s = ''.join(str(min(q, 2)) for q in gs).strip('0')
    if not s:
        return True
    group = r'1(?:2|2{15,})1'
    return fullmatch(group+r'(?:0{15,}'+group+r')*', s) is not None


def new_class(word):
    _, gs, _ = split(word)
    if separated(gs):
        return True
    values = list(predictions(gs))
    return bool(values) and 10000*sum(values) >= (len(gs)+1)*len(values)


def covered(word):
    return refill.covered(word) or new_class(word)


def fast(word):
    best = refill.fast(word)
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
