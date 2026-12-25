"""Make every second column a neighbor by zigzagging along a skew direction."""

from fractions import Fraction as F
from math import isqrt
from re import finditer

import contour
from fold import gap, move, score
import odd_slab
from shelf import stats
import shallow_columns as old
from shallow_columns import RATIO, passes, upper
import shells


def layout(word):
    runs = [a.span() for a in finditer('H{2,}', word)]
    # A matched join has no facing holes. Odd runs point away from it.
    end_short = set()
    i = 0
    while i+1 < len(runs):
        if all(b-a > 2 for a, b in runs[i:i+2]):
            end_short.add(i+1)
            i += 2
        else:
            i += 1
    tiles = []
    holes = set()
    off = 0
    for i, (start, end) in enumerate(runs):
        m = end-start
        d = [1, 1] if m == 2 else [2-m % 2]+[2]*((m-1)//2)
        if i in end_short:
            d.reverse()
        holes.update(off+j for j, depth in enumerate(d) if depth == 1)
        j = 0
        while j < len(d):
            # When the last column is short, put the triple there.
            triple = len(d) % 2 and (j+3 == len(d) if i in end_short else j == 0)
            part = tuple(d[j:j+2+int(triple)])
            tiles.append((start, off, part, sum(part)))
            j += len(part)
            off += len(part)
            start += sum(part)
    return tiles, holes, len(runs), off


def estimate(data):
    tiles, holes, r, N = data
    n = 2*N-len(holes)
    j, t = (sum(i+d in holes for i in holes) for d in (1, 2))
    return F(17*n-15*len(holes), 4)+r+j+t+(F(j*j, N) if N else 0)


def order(d, signs):
    if signs != (-1, 1):
        return odd_slab.tile_path(d, sum(d), signs)
    # First and last footprints are adjacent at equal level.
    path = ((0, 0), (2, 0), (1, 0), (1, 1), (2, 1))
    if d[-1] == 1:
        return tuple((2-x, j) for x, j in reversed(path))
    return (((0, 1),) if d[0] == 2 else ())+path


def location(i, w, offset):
    t, v = divmod(i+offset, 2*w)
    u, high = divmod(v, 2)
    x = t//2+(w-u if t % 2 else u+high)
    z = 2*t+high-x
    return (z, x) if offset >= 2*w else (x, z)


def hits(faces, w, offset):
    ans = 0
    for mask in faces:
        for i in mask:
            if (i+offset) % 2 == 0:
                continue
            t, v = divmod(i+offset, 2*w)
            a = i+4*(w-v//2)-3
            b = a+2 if t % 2 else a-2
            ans += (a > i+1 and a in mask)+(b > i+1 and b in mask and
                                           (b+offset)//(2*w) == t+1)
    return ans


def choose(faces, D, W):
    p = sum(i+1 in mask for mask in faces for i in mask)
    den = 2*(W+1)*(D+4*W-1)
    target = W*p*p-32*p*(D+4*W-1)
    for w in range(W, isqrt(W)-1, -1):
        for offset in range(4*w):
            if den*hits(faces, w, offset) >= target:
                return w, offset
    raise AssertionError('Missing zigzag average')


def build(word, data, k, w, offset):
    tiles = data[0]
    left, right = tiles[k][1], tiles[k+2][1]

    def loc(i):
        return location(i, w, offset)

    def tip(i, y):
        x, z = loc(i)
        return x, y, z

    def escape(i, y):
        # From a lower ending take the next position, from an upper
        # ending either positive unit reaches the next band.
        return tip(i+1, y) if (i+offset) % 2 == 0 else move(tip(i, y), (0, 0, 1))

    x0, z0 = loc(0)
    x0 -= 1
    path = []
    for t, (start, off, d, count) in enumerate(tiles):
        if t == k:
            piece = [(x0, j, z0) for j in range(1-d[0], 1)]
        elif t == k+1:
            start += count-d[-1]
            piece = [(x0, j, z0) for j in range(1, d[-1]+1)]
        else:
            side = -1 if t < k else 1
            ids = [left-1-i if t < k else i-right for i in range(off, off+len(d))]
            signs = tuple(side*(sum(loc(a))-sum(loc(b))) for a, b in zip(ids, ids[1:]))
            piece = [tip(ids[i], int(side > 0)+side*j) for i, j in order(d, signs)]
        length = start-len(path)
        if not path and length:
            first = escape(left-1, piece[0][1])
            path.extend(move(first, (0, 0, 1), i) for i in reversed(range(length)))
        elif t == k+1:
            step = (-1, 0, 0)
            a, b = move(path[-1], step), move(piece[0], step)
            path.extend(gap(length, b, a, b, step))
        elif length:
            path.extend(contour.route(path[-1], piece[0], length))
        path.extend(piece)
    if len(path) < len(word):
        x, y, z = escape(data[-1]-right-1, path[-1][1])
        path.append((x, y, z))
        xmax = max(p[0] for p in path)
        count = min(xmax+1-x, len(word)-len(path))
        path.extend((x+i, y, z) for i in range(1, count+1))
        path.extend((x+count, y, z-i) for i in range(1, len(word)-len(path)+1))
    return path


def slab(word, *, local=False, forced=None):
    h = word.count('H')
    W = 1+isqrt(h)
    reserve = 5*(W+8+h//isqrt(W)) if local else 0
    tiles, holes, r, N = layout(word[reserve:max(reserve, len(word)-reserve)])
    if len(tiles) < 4:
        return [(0, 0, j) for j in range(len(word))]
    if reserve:
        tiles = [(a+reserve, x, d, c) for a, x, d, c in tiles]
    data = tiles, holes, r, N
    k, D, sides = odd_slab.split(tiles)
    faces = [mask for _, mask in sides]
    w, offset = choose(faces, D, W) if forced is None else forced
    path = build(word, data, k, w, offset)
    if local:
        return [(-x, -y, -z) for x, y, z in path]
    return path


def count_test(word):
    h, g, r, ell = stats(word)
    if not h:
        return False
    slack = F(8*h-62*g+27*r+9*ell, 16)+F(4*r*r, 2*(h-g)+5*r)
    return 10**6*slack >= h


def new_class(word):
    h = word.count('H')
    return h > 0 and (count_test(word) or 10**6*(4*estimate(layout(word))-3*upper(word)) >= 4*h)


def covered(word):
    return new_class(word) or old.covered(word)


def fast(word):
    walk = slab(word)
    if passes(word, score(word, walk), (3, 4)):
        return walk
    return max((walk, old.fast(word)), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    v = score(word, path)
    if passes(word, v, (3, 4)) or (not covered(word) and passes(word, v, RATIO)):
        return path
    return shells.exact(word)
