"""Admit runs of two H's to the six-layer slab. See SHALLOW_COLUMNS.md."""

from fractions import Fraction as F
from math import isqrt
from re import finditer

import compression_gain as old
from compression_gain import RATIO, passes, upper
from fold import score
import odd_slab
from shelf import stats
import shells


def kept(m):
    return 2 if m < 4 else m-(m-1) % 3


def layout(word):
    tiles = []
    off = 0
    for run in finditer('H{2,}', word):
        start = run.start()
        m = kept(run.end()-start)
        d = [1, 1] if m == 2 else [2]+[3]*((m+2)//3-2)+[2]
        j = 0
        while j < len(d):
            size = 2+(len(d)-j) % 2
            depths = tuple(d[j:j+size])
            tiles.append((start, off, depths, sum(depths)))
            start += sum(depths)
            off += size
            j += size
    return tiles


def estimate(tiles):
    n, k, _, cuts, marks = odd_slab.parameters(tiles)
    if not n:
        return F(0)
    q, m = len(cuts), len(marks)
    j = sum(i+1 in mask for mask in (cuts, marks) for i in mask)
    return F(27*n, 2)+k-8*q-11*m+j+2*m+F(2*q*q+3*m*m, n)


def choose(faces, D, W):
    q, m = (sum(len(a) for a in masks) for masks in zip(*faces))
    den = (W+1)*(D+2*W-1)
    target = W*(2*q*q+3*m*m)-16*(2*q+3*m)*(D+2*W-1)
    for w in range(W, isqrt(W)-1, -1):
        for offset in range(2*w):
            for dz in (-1, 1):
                if 2*den*odd_slab.transverse(faces, w, offset, dz) >= target:
                    return w, offset, dz
    raise AssertionError('Missing transverse average')


def slab(word):
    tiles = layout(word)
    if len(tiles) < 4:
        return [(0, 0, i) for i in range(len(word))]
    k, D, faces = odd_slab.split(tiles)
    return odd_slab.build(word, tiles, k, *choose(faces, D, 1+isqrt(word.count('H'))))


def count_test(word):
    h, g, r, ell = stats(word)
    sizes = (b.end()-b.start() for b in finditer('H{2,}', word))
    excess = sum(m-kept(m) for m in sizes)
    return h > 0 and 180*(g-r)+200*excess <= 3*r+30*ell


def new_class(word):
    h = word.count('H')
    return h > 0 and (count_test(word) or 10**6*(4*estimate(layout(word))-3*upper(word)) >= 4*h)


def covered(word):
    return new_class(word) or old.covered(word)


def fast(word):
    if 'H' not in word:
        return old.fast(word)
    walk = slab(word)
    if passes(word, score(word, walk), (3, 4)):
        return walk
    return max((walk, old.fast(word)), key=lambda p: score(word, p))


def solve(word):
    walk = fast(word)
    val = score(word, walk)
    if passes(word, val, (3, 4)) or (not covered(word) and passes(word, val, RATIO)):
        return walk
    return shells.exact(word)
