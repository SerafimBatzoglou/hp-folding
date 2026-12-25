"""Recover backbone edges of omitted H residues in the slab. See REMNANT.md."""

from fractions import Fraction as F
from functools import cache
from math import lcm
from re import finditer

import shelf
import variable
from fold import score

WEIGHTS = ((627, 0, 369, 0, 0, 0, 4),
           (448, 5, 491, 0, 0, 0, 56),
           (153, 412, 56, 0, 313, 0, 66),
           (137, 438, 24, 0, 351, 0, 50),
           (0, 464, 0, 0, 480, 56, 0),
           (0, 295, 214, 0, 220, 0, 271),
           (0, 40, 474, 0, 0, 0, 486))


def decision(k, m):
    """Loss in units of 1/(2k) edge and whether to include a partial tile."""
    c = 12*k-3
    b = m % (2*k)
    saved = max(0, b-int(m < 2*k))
    omit = c*b-2*k*saved
    t = 2*k-b
    keep = (24*k-c)*t-2*k*max(0, 2*t-3)
    return (keep, True) if b >= k and keep < omit else (omit, False)


def tiles(word, k):
    for run in finditer('H+', word):
        start, end = run.span()
        rest = end-(end-start) % (2*k)
        for left in range(start, rest, 2*k):
            yield left, left+2*k
        if decision(k, end-start)[1]:
            yield rest, end


def slab(word, k, local=False):
    h, _, r, _ = shelf.stats(word)
    w = shelf.width(h, r, k)
    rise = 2*w+1+h//(2*k*w) if local else 0
    return shelf.pack(word, k, w, rise, select=tiles)


@cache
def rates(weights):
    ks = [(k, n) for k, n in zip(shelf.DEPTHS, weights) if n]
    a = sum(n*F(10*k-3, 2*k) for k, n in ks)/sum(weights)
    stop = 2*max(k for k, _ in ks)+lcm(*(2*k for k, _ in ks))
    b = max(sum(n*F(decision(k, m)[0], 2*k) for k, n in ks)
            for m in range(2, stop))/sum(weights)-a-1
    return a, b


def lower(h, g, r, weights, isolated=0):
    if not h:
        return 0
    a, b = rates(weights)
    assert b >= a
    loss = 0
    for k, n in zip(shelf.DEPTHS, weights):
        w = shelf.width(h, r, k)
        j = -(-(h+k*(r+1))//(4*k*w))
        loss += n*((6*k-1)*(2*w+j)+30*k-7)
    value = a*(h-g)-b*(r+1)-a+(b-a)*isolated-F(loss, sum(weights))
    return max(0, -(-value//1))


def sufficient(h, g, r, l, isolated=0):
    bound = max(lower(h, g, r, w, isolated) for w in WEIGHTS)
    return 4*bound >= 3*((20*h-8-2*g-3*(r+l))//4)


def improve(word, path, local=False):
    for k in shelf.DEPTHS:
        path = max((path, slab(word, k, local)), key=lambda p: score(word, p))
    return path


def fast(word):
    return improve(word, variable.fast(word))


def solve(word):
    return improve(word, variable.solve(word))
