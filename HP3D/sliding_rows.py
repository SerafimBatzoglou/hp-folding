"""Independently translate four-layer rows with one-sided extensions of H runs."""

from bisect import bisect_left
from dataclasses import dataclass
from itertools import product
from math import isqrt
from re import finditer

import borrow_slab
import cluster_gain as old
from cluster_gain import RATIO, passes, upper
import contour
import flag_cycles
from fold import gap, score
from shelf import stats
import shells


@dataclass(frozen=True)
class Tile:
    start: int
    end: int
    depths: tuple
    extra: int


def layout(word, negative, limit):
    if not negative:
        n = len(word)
        return [Tile(n-t.end, n-t.start, t.depths[::-1], t.extra)
                for t in reversed(layout(word[::-1], True, limit))]
    tiles = []
    for run in finditer('H{2,}', word):
        a, b = run.span()
        m = b-a
        d = [1, 1] if m == 2 else [2]*((m-1)//2)+[2-m % 2]
        j = 0
        while j < len(d):
            k = j+2+int(j+3 == len(d))
            depths = tuple(d[j:k])
            extra = 0
            end = a+sum(depths)
            if k == len(d) and depths[-1] == 1:
                while (extra < limit and word[end:end+2] == 'PH' and
                       word[end+2:end+3] != 'H'):
                    end += 2
                    extra += 1
            tiles.append(Tile(a, end, depths+(1,)*extra, extra))
            j = k
            a = end
    return tiles


def visit(tile, negative):
    if not negative:
        rev = Tile(tile.start, tile.end, tile.depths[::-1], tile.extra)
        return [(len(tile.depths)-1-i, y) for i, y in reversed(visit(rev, True))]
    n = len(tile.depths)-tile.extra
    d = tile.depths[:n]
    path = list(borrow_slab.order(d, sum(d), (-1,)*(n-1)))
    for j in range(tile.extra):
        path.extend(((n-1+j, 1), (n+j, 0)))
    return path


@dataclass
class Row:
    tiles: list
    width: int
    holes: set
    free: set
    requests: dict


def describe(word, side, z, tiles):
    dx = 1-2*(z % 2)
    holes, free, req = set(), set(), {}
    n = 0
    for j, t in enumerate(tiles):
        holes.update(dx*(n+i) for i, d in enumerate(t.depths) if d == 1)
        free.update(dx*(n+i) for i, d in enumerate(t.depths) if d == 2)
        if j and tiles[j-1].end < t.start:
            x, y = dx*(n-1), dx*n
            free.difference_update((x, y))
            s = word[tiles[j-1].end:t.start]
            if 'H' in s:
                p, q = tiles[j-1].depths[-1]-1, t.depths[0]-1
                if dx != side:
                    x, y, p, q, s = y, x, q, p, s[::-1]
                if p or q or s != 'PHP':
                    secondary = q == 0 and s.index('H') == len(s)-2
                    req[t.start] = (x, y, y+side), 2 if secondary else 2+p
        n += len(t.depths)
    free.difference_update((0, dx*(n-1)))
    return Row(tiles, n, holes, free, req)


def partition(word, side, w, s, limit, *, planner=layout, describe_row=describe):
    assert 0 < s <= w//6 and limit+4 <= w//4
    plans = {p: planner(word, p, limit) for p in (False, True)}
    starts = {p: [t.start for t in plan] for p, plan in plans.items()}
    rows = []
    span = w-s-2
    at = s+5
    while True:
        negative = (len(rows) % 2 == 0) == (side == 1)
        data = plans[negative]
        i = j = bisect_left(starts[negative], at)
        n = 0
        while j < len(data) and n+len(data[j].depths) <= span:
            n += len(data[j].depths)
            j += 1
        if j == len(data) and n < span:
            break
        row = describe_row(word, side, len(rows), data[i:j])
        rows.append(row)
        at = data[j-1].end+2*s+limit+10
    return rows


def origin(z, w, b):
    return w-2-b if z % 2 else 1+b


def payment(a, b, side, shift, chosen=None):
    # Row b at z+1 has horizontal origin shift relative to a at z.
    value = sum((x-shift in b.holes)+(x-shift-1 in b.holes) for x in a.holes)
    if side > 0:
        a, b, shift = b, a, -shift
    for key, (sites, pay) in a.requests.items():
        if all(x-shift in b.free for x in sites):
            value += pay
            if chosen is not None:
                chosen[key] = pay
    return value


def choose(rows, side, w, s):
    # Use a common shift for even rows and another for odd rows.
    # Every adjacent pair sees the product distribution.
    best = None
    for u, v in product(range(s), repeat=2):
        delta = origin(1, w, v)-origin(0, w, u)
        val = sum(payment(a, b, side, delta if j % 2 == 0 else -delta)
                  for j, (a, b) in enumerate(zip(rows, rows[1:])))
        if best is None or val > best[0]:
            best = val, u, v
    return best[1:]


def face(word, side, rows, w, offsets):
    chosen = {}
    start = [origin(z, w, offsets[z % 2]) for z in range(len(rows))]
    for z, (a, b) in enumerate(zip(rows, rows[1:])):
        payment(a, b, side, start[z+1]-start[z], chosen)
    return assemble(word, side, rows, w, offsets, chosen,
                    lambda a, b, letters, _: borrow_slab.route(a, b, letters))


def assemble(word, side, rows, w, offsets, chosen, route, *,
             traverse=visit, connect=contour.route):
    start = [origin(z, w, offsets[z % len(offsets)]) for z in range(len(rows))]
    path = [(-1, int(side == 1), 0)]
    for z, row in enumerate(rows):
        dx = 1-2*(z % 2)
        negative = dx == side
        off = start[z]
        for j, tile in enumerate(row.tiles):
            piece = [(off+dx*x, int(side == 1)+side*y, z)
                     for x, y in traverse(tile, negative)]
            letters = tile.start-len(path)
            if not j:
                count = 1+offsets[z % len(offsets)]
                first = [(off-dx*k, piece[0][1], z) for k in range(count, 0, -1)]
                assert letters-count >= 1
                path.extend(connect(path[-1], first[0], letters-count))
                path.extend(first)
            elif tile.start in chosen:
                path.extend(route(path[-1], piece[0], word[len(path):tile.start], chosen[tile.start]))
            elif letters:
                path.extend(contour.route(path[-1], piece[0], letters))
            path.extend(piece)
            assert len(path) == tile.end
            off += dx*len(tile.depths)
        y = path[-1][1]
        path.extend((x, y, z) for x in range(off, w if dx > 0 else -1, dx))
    return path, chosen


def local(word, w, s, limit=1, *, forced=None):
    return place(word, w, s, limit, partition, choose, face, forced)


def place(word, w, s, limit, split_rows, select, build, forced=None):
    h = word.count('H')
    if w < 4*(limit+4) or not s:
        return [(0, 0, j) for j in range(len(word))]
    s = min(s, w//6)
    reserve = 2*w+12+2*(h//w)
    ids = [i for i, c in enumerate(word) if c == 'H']
    if h < 2:
        return [(0, 0, j) for j in range(len(word))]
    mid = ids[h//2]
    chunks = word[:mid][::-1], word[mid:]
    paths = []
    for side, chunk in zip((-1, 1), chunks):
        rows = split_rows(chunk[:max(0, len(chunk)-reserve)], side, w, s, limit)
        if len(rows) < 2:
            return [(0, 0, j) for j in range(len(word))]
        pair = select(rows, side, w, s) if forced is None else forced
        path, _ = build(chunk, side, rows, w, pair)
        x, y, z = path[-1]
        if side == 1:
            x += 1 if x else -1
            path.append((x, y, z))
            if x == -1:
                x -= 1
                path.append((x, y, z))
            if y == 1:
                y += 1
                path.append((x, y, z))
        assert len(path) <= len(chunk)
        path.extend((x, y, z-side*j) for j in range(1, len(chunk)-len(path)+1))
        paths.append(path)
    return [(-x, -y, -z) for x, y, z in paths[0][::-1]+paths[1]]


def new_class(word):
    h, g, r, ell = stats(word)
    if h == 0 or 1000*(12*h-120*g+151*r+18*ell) < h:
        return False
    prev = None
    for a in finditer('H{2,}', word):
        start, end = a.span()
        if end-start != 2 and (end-start) % 2 == 0:
            return False
        if prev is not None:
            s = word[prev:start]
            if 'H' not in s or not (s.startswith('PH') or s.endswith('HP')):
                return False
        prev = end
    return True


def covered(word):
    return new_class(word) or old.covered(word)


def block(word, w, s):
    return max((old.block(word, w, s), local(word, w, s)), key=lambda p: score(word, p))


def fast(word):
    h = word.count('H')
    if h >= 512:
        w = isqrt(h)
        trial = local(word, w, max(1, isqrt(w)), 3)
        if passes(word, score(word, trial), (3, 4)):
            return trial
    prior = old.fast(word)
    if h < 512 or not new_class(word) or passes(word, score(word, prior), (3, 4)):
        return prior
    ids = [i for i, c in enumerate(word) if c == 'H']
    extra = flag_cycles.piece(word, ids, local)
    return max((trial, prior, extra), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    v = score(word, path)
    if passes(word, v, (3, 4)) or (not covered(word) and passes(word, v, RATIO)):
        return path
    return shells.exact(word)
