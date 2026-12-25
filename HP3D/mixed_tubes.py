"""Return one or many isolated H's on the same four-layer slab. See MIXED_TUBES.md."""

from re import finditer

import flag_cycles
from fold import score, split
import prism_gain
from prism_gain import RATIO, passes, upper
from ridge_slots import allowance
from shelf import stats
import shells
import sliding_rows as rows
import tube_rows as tube


def describe(word, side, z, tiles):
    row = tube.describe(word, side, z, tiles)
    dx = 1-2*(z % 2)
    n = 0
    row.singles = {}
    row.incoming = set()
    for i, tile in enumerate(tiles):
        if i:
            prev = tiles[i-1]
            a, b = prev.end, tile.start
            if word.count('H', a, b) == 1:
                x = dx*(n-int(dx == side))
                positive = (prev.depths[-1] == tile.depths[0] == 1 and b-a == 3)
                row.singles[b] = (x, 1 if positive else -1)
                if positive:
                    row.incoming.add(x)
        n += len(tile.depths)
    return row


def partition(word, side, w, s, limit=0):
    return rows.partition(word, side, w, s, limit, planner=tube.layout, describe_row=describe)


def choose(data, side, w, s):
    """Add weight-one requests to the conditional means in tube_rows."""
    n = len(data)
    counts = tube.available(data, side, w, s)
    demands = []
    for z, row in enumerate(data):
        total = [0]*w
        for b in range(s):
            origin = rows.origin(z, w, b)
            for x in row.incoming:
                total[origin+x] += 1
        demands.append(total)
    start, offsets = [None]*n, [None]*n

    def value(z):
        result = tube.value(data, side, w, s, counts, start, z)
        j = z-side
        if not 0 <= j < n:
            return result
        # Each request with positive direction is evaluated from its donor row.
        extra = 0
        for x, direction in data[z].singles.values():
            if direction < 0:
                u = x+start[z]
                if start[j] is None:
                    extra += counts[j][1][u]
                else:
                    t = u-start[j]
                    extra += s*(t in data[j].free and t+side in data[j].free)
        for x in data[z].free:
            if x+side in data[z].free:
                u = x+start[z]
                if start[j] is None:
                    extra += demands[j][u]
                else:
                    extra += s*(u-start[j] in data[j].incoming)
        return result+s**3*extra

    for z in range(n-1, -1, -1) if side == 1 else range(n):
        prior = [z+side*j for j in range(5) if 0 <= z+side*j < n]
        best = -1
        for i in range(s):
            start[z] = rows.origin(z, w, i)
            val = sum(value(j) for j in prior)
            if val > best:
                best, offsets[z] = val, i
        start[z] = rows.origin(z, w, offsets[z])
    return offsets


def face(word, side, data, w, offsets):
    start = [rows.origin(z, w, i) for z, i in enumerate(offsets)]
    chosen = {}
    for z, row in enumerate(data):
        tube.value(data, side, w, 1, None, start, z, chosen)
        for key, (x, direction) in row.singles.items():
            j = z+side*direction
            if 0 <= j < len(data):
                t = x+start[z]-start[j]
                if t in data[j].free and t+side in data[j].free:
                    chosen[key] = 0, 1
    return rows.assemble(word, side, data, w, offsets, chosen, tube.route)


def local(word, w, s):
    return rows.place(word, w, s, 0, partition, choose, face)


def counts(word):
    h, g, r, ell = stats(word)
    sizes = [len(t[0]) for t in finditer('1+', ''.join('1' if x else '0' for x in split(word)[1]))]
    return h, g, r, ell, sizes.count(2), sum(x >= 3 for x in sizes)


def new_class(word):
    h, g, r, ell, j, k = counts(word)
    if h == 0:
        return False
    lower = 423*(h-g)+75*(r+j)+275*k
    bound = 20*h-2*g-3*(r+ell)-allowance(g, r, ell)
    return 10000*lower >= 187500*bound+h


def covered(word):
    return new_class(word) or prism_gain.covered(word)


def block(word, w, s):
    return max((prism_gain.block(word, w, s), local(word, w, s)),
               key=lambda p: score(word, p))


def fast(word):
    walk = prism_gain.fast(word)
    if word.count('H') < 512 or not new_class(word) or passes(word, score(word, walk), (3, 4)):
        return walk
    indices = [i for i, c in enumerate(word) if c == 'H']
    extra = flag_cycles.piece(word, indices, block)
    return max((walk, extra), key=lambda p: score(word, p))


def solve(word):
    walk = fast(word)
    value = score(word, walk)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return walk
    return shells.exact(word)
