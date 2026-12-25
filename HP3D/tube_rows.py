"""Feed skipped strings of isolated H's into four free rows of a matched slab."""

from math import isqrt
from re import finditer

import borrow_slab
import crossing
import flag_cycles
from fold import score
import paired_rows
import return_tube as tube
from shelf import stats
import shells
import sliding_rows as old
from sliding_rows import RATIO, passes, upper, origin


def layout(word, negative, limit):
    return [old.Tile(a, a+n, d, 0) for a, _, d, n in paired_rows.layout(word)[0]]


def describe(word, side, z, tiles):
    row = old.describe(word, side, z, tiles)
    row.requests.clear()
    dx = 1-2*(z % 2)
    n = 0
    for j, t in enumerate(tiles):
        if j:
            a = tiles[j-1]
            k = word.count('H', a.end, t.start)
            if k >= 2:
                x = dx*(n-int(dx == side))
                row.requests[t.start] = (x, a.depths[-1]+t.depths[0]-2, max(0, (k-2)//3-1))
        n += len(t.depths)
    return row


def partition(word, side, w, s, limit=0):
    return old.partition(word, side, w, s, limit, planner=layout, describe_row=describe)


def available(rows, side, w, s):
    """For each unassigned row count the shifts allowing each test."""
    data = []
    for z, row in enumerate(rows):
        holes, two, three = [[0]*w for _ in range(3)]
        for i in range(s):
            o = origin(z, w, i)
            for x in row.holes:
                holes[o+x] += 1
            for x in row.free:
                if x+side in row.free:
                    two[o+x] += 1
                    if x+2*side in row.free:
                        three[o+x] += 1
        data.append((holes, two, three))
    return data


def value(rows, side, w, s, counts, start, z, chosen=None):
    """Expected credits from row z with known origin, multiplied by s**4."""
    def ask(j, x, size):
        r = z-side*j
        if not (0 <= r < len(rows) and 0 <= x < w):
            return 0
        if start[r] is None:
            return counts[r][size][x]
        t = x-start[r]
        if size == 0:
            return s*(t in rows[r].holes)
        free = rows[r].free
        return s*(t in free and t+side in free and (size == 1 or t+2*side in free))

    o = start[z]
    rebate = sum(ask(1, o+x, 0)+ask(1, o+x+side, 0) for x in rows[z].holes)
    val = rebate*s**3
    for key, (x, extra, inside) in rows[z].requests.items():
        x += o
        a = ask(1, x, 1)
        if not a:
            continue
        b = ask(2, x, 1)
        c = ask(1, x, 2)
        pay = 2*a*s**3+((2+extra)*a+c)*b*s**2
        fold = inside and b and ask(3, x, 1)*ask(4, x, 1)
        pay += inside*a*b*fold
        if chosen is not None:
            assert s == 1
            chosen[key] = (2 if fold else 1 if b else 0, pay)
        val += pay
    return val


def choose(rows, side, w, s):
    counts = available(rows, side, w, s)
    n = len(rows)
    start, offsets = [None]*n, [None]*n
    # Fix each source before its targets. Earlier sources at distance <=4
    # are the only other terms that change upon assignment of this row.
    for z in range(n-1, -1, -1) if side == 1 else range(n):
        prev = [z+side*j for j in range(5) if 0 <= z+side*j < n]
        best = -1
        for i in range(s):
            start[z] = origin(z, w, i)
            v = sum(value(rows, side, w, s, counts, start, j) for j in prev)
            if v > best:
                best, offsets[z] = v, i
        start[z] = origin(z, w, offsets[z])
    return offsets


def route(a, b, letters, choice):
    style, _ = choice
    if style == 0:
        return borrow_slab.route(a, b, letters)
    side = 1 if a[1] > 0 else -1
    if b[0]-a[0] != side:
        return route(b, a, letters[::-1], choice)[::-1]
    base = int(side > 0)
    p, q = (side*(v[1]-base) for v in (a, b))
    return [(a[0]+side*x, base+side*y, a[2]+side*z)
            for x, y, z in tube.pair(p, q, letters, inside=style == 2)]


def face(word, side, rows, w, offsets):
    start = [origin(z, w, i) for z, i in enumerate(offsets)]
    chosen = {}
    for z in range(len(rows)):
        value(rows, side, w, 1, None, start, z, chosen)
    return old.assemble(word, side, rows, w, offsets, chosen, route)


def local(word, w, s):
    return old.place(word, w, s, 0, partition, choose, face)


def new_class(word):
    h, g, r, ell = stats(word)
    if not h or 1000*(200*h-1486*g+1453*r+225*ell) < h:
        return False
    return all(group.end()-group.start() >= 3 for group in finditer(
        '1+', ''.join(str(int(len(m) > 0)) for m in word.strip('P').split('H')[1:-1])))


def covered(word):
    return new_class(word) or old.covered(word)


def block(word, w, s):
    p = local(word, w, s)
    if word.count('H') >= 473:
        # Use the guarded core with the same height convention as the portfolio.
        return max((p, crossing.block(word, w, s)), key=lambda v: score(word, v))
    return p


def fast(word):
    h = word.count('H')
    if h < 512 or not new_class(word):
        return old.fast(word)
    w = isqrt(h)
    trial = local(word, w, max(1, min(4, isqrt(w))))
    if passes(word, score(word, trial), (3, 4)):
        return trial
    prior = old.fast(word)
    if passes(word, score(word, prior), (3, 4)):
        return prior
    ids = [i for i, a in enumerate(word) if a == 'H']
    extra = flag_cycles.piece(word, ids, block)
    return max((trial, prior, extra), key=lambda v: score(word, v))


def solve(word):
    p = fast(word)
    v = score(word, p)
    if passes(word, v, (3, 4)) or (not covered(word) and passes(word, v, RATIO)):
        return p
    return shells.exact(word)
