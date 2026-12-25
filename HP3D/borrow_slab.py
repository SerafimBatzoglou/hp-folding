"""Bring an isolated H to a pair of unoccupied lanes above a neighboring row."""

from bisect import bisect_left, bisect_right
from fractions import Fraction
from math import isqrt
from re import finditer

import contour
from fold import ladder, score, split
import odd_slab as old
from odd_slab import RATIO, passes, upper
import ripple
import shells


def patch(p, q, a, b):
    """Two heights, lengths on either side of the H to retain. Coordinates X,Y,Z."""
    up = (0, 1, 0)
    c = (0, 2, 0)
    if not p and not q and a == b == 1:
        return [(0, 1, 0), c, (1, 1, 0)]
    secondary = not q and b == 1
    first = [] if p else [(0, 1, 0)]
    n = a-len(first)
    d = (0, 2 if secondary else 3, -1)
    if n:
        first += [c] if n == 1 else ladder(n, c, d, up)
    if secondary:
        return first+[(1, 2, -1), (1, 1, 0)]
    e = (1, 2, -1)
    last = [e] if b == 1 else ladder(b, e, (1, 1+q, 0), up)
    return first+[(0, 2, -1)]+last


def route(start, end, letters):
    side = 1 if start[1] > 0 else -1
    if end[0]-start[0] != side:
        return route(end, start, letters[::-1])[::-1]
    base = int(side > 0)
    p, q = (side*(v[1]-base) for v in (start, end))
    a = letters.index('H')
    return [(start[0]+side*x, base+side*y, start[2]+side*z)
            for x, y, z in patch(p, q, a, len(letters)-1-a)]


def order(depths, count, signs):
    if len(depths) == 3 and signs == (-1, 1):
        extra = ((0, 1),) if depths[0] == 2 else ()
        return extra+((0, 0), (1, 0), (1, 1), (2, 1))
    return old.tile_path(depths, count, signs)


def layout(word):
    tiles, holes, requests = [], set(), {}
    off = end = n = 0
    for run in finditer('H{2,}', word):
        start, stop = run.span()
        m = stop-start
        size = max(2, (m+1)//2)
        depths = [1, 1] if m == 2 else [2-m % 2]+[2]*(size-1)
        if tiles:
            inside = word[end:start].count('H')
            side = 1 if (inside == 1 and start-end == 3 and
                         depths[0] == tiles[-1][2][-1] == 1) else -1
            pay = min(2, inside)
            if inside == 1 and word[end+1] == word[start-2] == 'P':
                pay = 2
            requests[off-1] = len(tiles), side, pay
        j = 0
        while j < size:
            d = tuple(depths[j:j+2+(size-j) % 2])
            tiles.append((start, off, d, sum(d)))
            holes.update(off+i for i, v in enumerate(d) if v == 1)
            j += len(d)
            off += len(d)
            start += sum(d)
        end = stop
        n += m
    return tiles, holes, requests, n


def estimate(data, w):
    """Averaged lower estimate, up to the boundary and turn terms."""
    tiles, holes, requests, n = data
    f = sorted(holes)
    j = sum(i+1 in holes for i in holes)
    fixed = Fraction(17*n-15*len(f), 4)+len(requests)+j
    val = sum(bisect_left(f, i+2*w)-bisect_left(f, i+2) for i in f)
    keys = sorted(requests)
    for i, (_, _, pay) in requests.items():
        others = bisect_right(keys, i+2*w)-bisect_left(keys, i-2*w)-1
        val += pay*max(0, w-others)
    return fixed+Fraction(val, w)


def faces(data, *, local=False, fixed=None):
    tiles, holes, requests, _ = data
    k = fixed
    if k is None:
        k = min(range(1, len(tiles)-2),
                key=lambda i: abs(2*tiles[i+1][1]-tiles[-1][1]-len(tiles[-1][2])))
    a, b = tiles[k][1], tiles[k+2][1]
    length = tiles[-1][1]+len(tiles[-1][2])
    if local:
        while a < length-b:
            k += 1
            a, b = tiles[k][1], tiles[k+2][1]
    sides = []
    for sigma, N in ((-1, a), (1, length-b)):
        def at(i):
            return a-1-i if sigma < 0 else i-b
        cuts = {at(i) for i in holes if 0 <= at(i) < N}
        active = {}
        for i, key in requests.items():
            t = min(at(i), at(i+1))
            if 0 <= t < N-1:
                active[t] = key
        sides.append((sigma, N, cuts, active))
    return k, sides


def transfers(sides, w, offset, dz, *, margin=4):
    chosen = set()
    amount = 0
    for side, N, cuts, active in sides:
        amount += ripple.hits(cuts, w, offset, dz)
        for i, (t, z, pay) in active.items():
            if not pay:
                continue
            col = (i+offset) % w
            if not margin <= col <= w-2-margin or not margin <= i < N-1-margin:
                continue
            j = i+2*(w-1-col) if dz == z*side else i-2*(col+1)
            if not margin <= j < N-1-margin or any(k in active for k in (j-1, j, j+1)):
                continue
            chosen.add(t)
            amount += pay
    return amount, chosen


def best(sides, w):
    winner = None
    for offset in range(2*w):
        for dz in (1, -1):
            amount, chosen = transfers(sides, w, offset, dz)
            if winner is None or amount > winner[0]:
                winner = amount, offset, dz, chosen
    return winner


def build(word, data, k, w, offset, dz, chosen, *, visit=order):
    def link(t, start, end, letters):
        if t in chosen:
            return route(start, end, letters)
        return contour.route(start, end, len(letters))
    return old.build(word, data[0], k, w, offset, dz, order=visit, link=link)


def width(word):
    return max(12, 1+isqrt(word.count('H')))


def slab(word):
    data = layout(word)
    if len(data[0]) < 4:
        return [(0, 0, j) for j in range(len(word))]
    k, sides = faces(data)
    w = width(word)
    return build(word, data, k, w, *best(sides, w)[1:])


def blocks(word):
    """Seven runs and seven positive groups per unit, apart from the final residue."""
    runs = [m.span() for m in finditer('H{2,}', word)]
    if not runs or len(runs) % 7 or word[:runs[0][0]].count('H'):
        return False
    if word[runs[-1][1]:].count('H'):
        return False
    for i in range(0, len(runs), 7):
        if sorted(b-a for a, b in runs[i:i+7]) != [2, 2, 2, 3, 3, 3, 118]:
            return False
    for (_, a), (b, _) in zip(runs, runs[1:]):
        gaps = split('H'+word[a:b]+'H')[1]
        if len(gaps) != 4 or sum(v >= 2 for v in gaps) < 3:
            return False
    return True


def new_class(word):
    h = word.count('H')
    return h > 0 and (blocks(word) or
                      10**6*(4*estimate(layout(word), width(word))-3*upper(word)) >= 4*h)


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
    value = score(word, walk)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return walk
    return shells.exact(word)
