"""Restore whole omitted H runs above the six-layer slab. See PRISM_ROWS.md."""

from dataclasses import dataclass
from re import finditer

import combined_gain
from combined_gain import passes, upper
import contour
import deep_return
import flag_cycles
from fold import score
import odd_slab
import return_tube
from ridge_slots import allowance
from shelf import stats
import shells
import sliding_rows as rows

RATIO = combined_gain.RATIO


def bridge(a, b, count):
    # Pad and turn endpoints can differ by two levels.
    if abs(b[1]-a[1]) <= 1:
        return contour.route(a, b, count)
    if abs(a[1]) > abs(b[1]):
        return bridge(b, a, count)[::-1]
    tip = a[0], a[1]+(1 if b[1] > 0 else -1), a[2]
    return [tip]+contour.route(tip, b, count-1)


def long_path(a, b, letters, *, build=return_tube.tube):
    """Use two clear rows. Each omitted H run contributes one representative."""
    side = 1 if a[1] > 0 else -1
    if b[0]-a[0] != side:
        return long_path(b, a, letters[::-1], build=build)[::-1]
    base = int(side > 0)
    p, q = (side*(v[1]-base) for v in (a, b))
    left = [(0, y, 0) for y in range(p+1, 3)]
    right = [(1, y, 0) for y in range(2, q, -1)]
    middle = letters[len(left):len(letters)-len(right)]
    flags = ['P']*len(middle)
    for run in finditer('H+', middle):
        flags[run.start()] = 'H'
    tube = build(''.join(flags))
    patch = left+[(x, y+2, z) for x, y, z in tube]+right
    return [(a[0]+side*x, base+side*y, a[2]+side*z) for x, y, z in patch]


def link(a, b, letters, style):
    return (long_path if style == 2 else deep_return.route)(a, b, letters)


def layout(word, negative, limit):
    return [rows.Tile(a, a+n, d, 0) for a, _, d, n in odd_slab.layout(word)]


def visit(tile, negative):
    d = tile.depths
    return odd_slab.tile_path(d, tile.end-tile.start, (-1 if negative else 1,)*(len(d)-1))


@dataclass
class Row:
    tiles: list
    width: int
    cuts: set
    marks: set
    free: set
    requests: dict
    incoming: dict


def describe(word, side, z, tiles, *, credit=lambda k: k//3-1, count_pair=False):
    dx = 1-2*(z % 2)
    cuts, marks, free, requests, incoming = set(), set(), set(), {}, {}
    n = 0
    for j, tile in enumerate(tiles):
        for i, d in enumerate(tile.depths):
            x = dx*(n+i)
            if d < 3:
                cuts.add(x)
            if d == 1:
                marks.add(x)
            if d == 3:
                free.add(x)
        if j and tiles[j-1].end < tile.start:
            a = tiles[j-1]
            x = dx*(n-int(dx == side))
            free.difference_update((x, x+side))
            letters = word[a.end:tile.start]
            k = sum(1 for _ in finditer('H+', letters))
            if k:
                p, q = a.depths[-1], tile.depths[0]
                if dx != side:
                    p, q, letters = q, p, letters[::-1]
                _, direction, pay = deep_return.patch(p, q, letters)
                first = min(2, letters.count('H') if count_pair else k)
                assert pay >= first
                extra = max(0, credit(k)-first)
                requests[tile.start] = x, direction, first, extra
                if direction == 1:
                    incoming[x] = first
        n += len(tile.depths)
    free.difference_update((0, dx*(n-1)))
    return Row(tiles, n, cuts, marks, free, requests, incoming)


def partition(word, side, w, s, limit=0):
    return rows.partition(word, side, w, s, limit, planner=layout, describe_row=describe)


def masks(row, side):
    return (row.cuts, row.marks, {x for x in row.free if x+side in row.free}, row.incoming)


def choose(data, side, w, s):
    """Maximize a conditional mean with denominator s**2 at the chosen source."""
    tabs = [masks(row, side) for row in data]
    n = len(data)
    means = []
    for z, table in enumerate(tabs):
        sums = [[0]*w for _ in table]
        for i in range(s):
            start = rows.origin(z, w, i)
            for totals, mask in zip(sums, table, strict=True):
                for x in mask:
                    totals[start+x] += 1 if type(mask) is set else mask[x]
        means.append(sums)
    assigned = [None]*n
    offsets = [None]*n

    def ask(z, x, kind):
        if not 0 <= z < n or not 0 <= x < w:
            return 0
        if assigned[z] is None:
            return means[z][kind][x]
        y = x-assigned[z]
        mask = tabs[z][kind]
        return s*(mask.get(y, 0) if kind == 3 else y in mask)

    def contribution(z):
        if not 0 <= z < n:
            return 0
        origin = assigned[z]
        j = z-side
        val = 0
        for kind in (0, 1):
            for x in tabs[z][kind]:
                u = x+origin
                val += ask(j, u, kind)+ask(j, u+side, kind)
                if kind:
                    val += ask(j, u, 0)
        # Look in the reverse direction for a request asking only for contacts.
        for x in tabs[z][2]:
            val += ask(j, x+origin, 3)
        extra = 0
        for x, direction, first, bonus in data[z].requests.values():
            u = origin+x
            a = ask(j, u, 2)
            if direction < 0:
                val += first*a
            if bonus:
                extra += bonus*a*ask(j-side, u, 2)
        return s*val+extra

    for z in range(n-1, -1, -1) if side > 0 else range(n):
        best = -1
        for i in range(s):
            assigned[z] = rows.origin(z, w, i)
            value = sum(contribution(z+side*t) for t in range(3))
            if value > best:
                best, offsets[z] = value, i
        assigned[z] = rows.origin(z, w, offsets[z])
    return offsets


def choices(data, side, w, offsets):
    start = [rows.origin(z, w, offsets[z]) for z in range(len(data))]

    def clear(z, x):
        if not 0 <= z < len(data):
            return False
        return x-start[z] in data[z].free and x+side-start[z] in data[z].free

    chosen = {}
    for z, row in enumerate(data):
        for key, (x, direction, _, bonus) in row.requests.items():
            u = x+start[z]
            if bonus and clear(z-side, u) and clear(z-2*side, u):
                chosen[key] = 2
            elif clear(z+direction*side, u):
                chosen[key] = 1
    return chosen


def face(word, side, data, w, offsets):
    selected = choices(data, side, w, offsets)
    return rows.assemble(word, side, data, w, offsets, selected, link,
                         traverse=visit, connect=bridge)


def local(word, w, s, *, forced=None):
    return rows.place(word, w, s, 0, partition, choose, face, forced)


def block(word, w, s):
    return max((combined_gain.block(word, w, s), local(word, w, s)),
               key=lambda p: score(word, p))


def new_class(word):
    h, g, r, ell = stats(word)
    if not h:
        return False
    # 4.54593 h - 4.281 g - 4.4685 r >= 3D/16 + h/10**6.
    bound = 20*h-2*g-3*(r+ell)-allowance(g, r, ell)
    return 4545929*h-4281000*g-4468500*r >= 187500*bound


def covered(word):
    return new_class(word) or combined_gain.covered(word)


def fast(word, *, ratio=RATIO):
    prior = combined_gain.fast(word)
    required = (3, 4) if new_class(word) else ratio
    if word.count('H') < 512 or passes(word, score(word, prior), required):
        return prior
    ids = [i for i, a in enumerate(word) if a == 'H']
    trial = flag_cycles.piece(word, ids, block)
    return max((prior, trial), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
