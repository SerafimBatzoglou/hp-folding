"""Returns to a six-layer surface from the intervening string between kept runs."""

from math import isqrt
from re import finditer

import borrow_slab
import contour
import core_returns
from fold import ladder, score, split
import odd_mix
from odd_mix import RATIO, passes, upper
import odd_slab
import shelf
import shells


def approach(x, p, length):
    """Reach (x,3,-1) from (x,p-1,0), with p at least two."""
    up = (0, 1, 0)
    path = [(x, 2, 0)] if p == 2 else []
    remaining = length-len(path)
    assert remaining >= 0
    if remaining:
        c, d = (x, 3, 0), (x, 4, -1)
        path.extend([c] if remaining == 1 else ladder(remaining, c, d, up))
    return path


def patch(p, q, letters):
    """Normalize to increasing X. Return the path, requested row and guaranteed contacts."""
    assert 1 <= p <= 3 and 1 <= q <= 3 and abs(p-q) <= 1
    assert letters[0] == letters[-1] == 'P' and 'H' in letters
    n = len(letters)
    left, right = p == 1 and letters[1] == 'H', q == 1 and letters[-2] == 'H'
    if left or right:
        assert p <= 2 and q <= 2
        if n == 3 and p == q == 1:
            return [(0, 1, 0), (0, 2, 0), (1, 1, 0)], 1, 2
        start = [(0, i, 0) for i in range(p, 3)]
        end = [(1, i, 0) for i in range(2, q-1, -1)]
        body = shelf.route(start[-1], end[0], n-len(start)-len(end))
        return start+body+end, 1, 2*left+2*right

    # Make each endpoint at least two levels deep.
    a = [(0, 1, 0)] if p == 1 else []
    b = [(1, 1, 0)] if q == 1 else []
    p, q = max(2, p), max(2, q)
    inside = letters[len(a):n-len(b)]
    i = inside.find('HH')
    if i >= 0:
        path = approach(0, p, i)+[(0, 3, -1), (1, 3, -1)]
        path += approach(1, q, len(inside)-2-i)[::-1]
        return a+path+b, -1, 3
    i = inside.index('H')
    j = len(inside)-i-1
    body = borrow_slab.patch(p-2, q-2, i, j)
    special = p == q == 2 and i == j == 1
    payment = 1 if j == 1 and q == 2 else 2
    return a+[(x, y+1, z) for x, y, z in body]+b, 1 if special else -1, payment


def route(start, end, letters):
    side = 1 if start[1] > 0 else -1
    if end[0]-start[0] != side:
        return route(end, start, letters[::-1])[::-1]
    base = int(side == 1)
    p, q = (1+side*(pt[1]-base) for pt in (start, end))
    body = patch(p, q, letters)[0]
    return [(start[0]+side*x, base+side*y, start[2]+side*z) for x, y, z in body]


def requests(word, tiles):
    stop = prev = 0
    table = {}
    for t, (start, off, depths, count) in enumerate(tiles):
        if t and start > stop:
            letters = word[stop:start]
            direction = -1
            amount = 0
            if 'H' in letters:
                _, direction, cost = patch(prev, depths[0], letters)
                _, back, val = patch(depths[0], prev, letters[::-1])
                assert direction == back
                amount = min(cost, val)
            table[off-1] = t, direction, amount
        stop = start+count
        prev = depths[-1]
    return table


def prepare(word, w):
    h = word.count('H')
    reserve = w+6+h//w
    tiles = odd_slab.layout(word[:max(0, len(word)-reserve)])
    if w < 12 or len(tiles) < 8:
        return None
    k, _, cuts = odd_slab.split(tiles, local=True)
    data = tiles, set(), requests(word, tiles), None
    _, sides = borrow_slab.faces(data, fixed=k)
    return data, k, cuts, sides


def trial(config, w, offset, dz):
    _, _, cuts, sides = config
    val, chosen = borrow_slab.transfers(sides, w, offset, dz)
    return val+odd_slab.transverse(cuts, w, offset, dz), chosen


def place(word, config, w, offset, dz, chosen):
    data, k, _, sides = config

    def link(t, start, end, letters):
        if t in chosen:
            return route(start, end, letters)
        return contour.route(start, end, len(letters))

    path = odd_slab.build(word, data[0], k, w, offset, dz, link=link)
    return core_returns.finish(word, path, data, sides, w, offset, dz)


def local(word, w):
    config = prepare(word, w)
    if config is None:
        return [(0, 0, i) for i in range(len(word))]
    best = None
    for off in range(2*w):
        for dz in (-1, 1):
            price, chosen = trial(config, w, off, dz)
            if best is None or price > best[0]:
                best = price, off, dz, chosen
    return place(word, config, w, *best[1:])


def new_class(word):
    runs = [m.span() for m in finditer('H{3,}', word)]
    if not runs or 'H' in word[:runs[0][0]] or 'H' in word[runs[-1][1]:]:
        return False
    if any(b-a < 24 or (b-a) % 3 for a, b in runs):
        return False
    for (_, a), (b, _) in zip(runs, runs[1:]):
        gaps = split('H'+word[a:b]+'H')[1]
        if len(gaps) != 8 or gaps.count(0) != 1 or sum(m > 1 for m in gaps) < 4:
            return False
    return True


def covered(word):
    return new_class(word) or odd_mix.covered(word)


def fast(word):
    if new_class(word):
        w = max(12, 1+isqrt(word.count('H')))
        path = local(word, w)
        if passes(word, score(word, path), (3, 4)):
            return path
        return max((path, odd_mix.fast(word)), key=lambda p: score(word, p))
    return odd_mix.fast(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
