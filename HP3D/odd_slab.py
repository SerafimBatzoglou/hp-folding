"""Fill a slab of depth three per face with pairs and triples of columns."""

from fractions import Fraction
from functools import cache
from math import isqrt
from re import finditer

import alternating_braid as old
from alternating_braid import RATIO, passes, upper
import contour
from fold import STEPS, diff, gap, move, score
import ripple
import shells


def columns(m):
    """Depths before moving a hole. A run of three still needs one deletion."""
    if m == 3:
        return [2, 2]
    n = (m+2)//3
    q = 3*n-m
    return [3-int(q > 0)]+[3]*(n-2)+[3-int(q == 2)]


def layout(word):
    runs = [(a.start(), a.end()-a.start()) for a in finditer('H{3,}', word)]
    depths = [columns(m) for _, m in runs]
    triples = {i for i, (_, m) in enumerate(runs) if m == 3}
    shifts = {}
    for i in sorted(triples):
        if i not in shifts and i+1 in triples:
            shifts[i], shifts[i+1] = 1, 0
    for i in triples:
        if i not in shifts:
            if i and depths[i-1][-1] == 2:
                shifts[i] = 0
            elif i+1 < len(runs) and depths[i+1][0] == 2:
                shifts[i] = 1
    for i, j in shifts.items():
        depths[i][j] = 1

    tiles = []
    at = 0
    for (start, m), d in zip(runs, depths):
        j = 0
        while j < len(d):
            size = 2+((len(d)-j) % 2)
            heights = tuple(d[j:j+size])
            count = 3 if m == 3 else sum(heights)
            tiles.append((start, at, heights, count))
            j += size
            at += size
            start += count
    return tiles


def parameters(tiles):
    cuts, moved = set(), set()
    K = S = N = 0
    end = -1
    for start, off, heights, count in tiles:
        K += start != end
        end = start+count
        S += count == 3
        for d in heights:
            if d < 3:
                cuts.add(N)
            if d == 1:
                moved.add(N)
            N += 1
    return N, K, S, cuts, moved


def estimate(tiles):
    """Contact lower estimate before sublinear boundary losses."""
    N, K, S, cuts, moved = parameters(tiles)
    if not N:
        return Fraction(0)
    Q, M = len(cuts), len(moved)
    adj = sum(i+1 in mask for mask in (cuts, moved) for i in mask)
    return (Fraction(27*N, 2)+K-8*Q-11*S+adj+2*M
            + Fraction(2*Q*Q+4*M*M, N))


def split(tiles, *, local=False):
    """Leave two adjacent tiles for the crossing, nearly bisecting the columns."""
    N, _, _, cuts, inner = parameters(tiles)
    k = min(range(1, len(tiles)-2), key=lambda i: abs(tiles[i+1][1]*2-N))
    a, b = tiles[k][1], tiles[k+2][1]
    if local:
        while a < N-b:
            k += 1
            a, b = tiles[k][1], tiles[k+2][1]

    def halves(mask):
        return {a-1-i for i in mask if i < a}, {i-b for i in mask if i >= b}

    return k, max(a, N-b), tuple(zip(halves(cuts), halves(inner)))


def transverse(faces, w, offset, dz):
    """Edges between rows. Ignore consecutive positions in footprint order."""
    hits = 0
    for side, (cuts, moved) in zip((-1, 1), faces):
        hits += ripple.hits(cuts, w, offset, dz)+ripple.hits(moved, w, offset, dz)
        for i in moved:
            # A hole one below the surface points to the outer level at z-side.
            col = (i+offset) % w
            j = i+2*(w-col)-1 if dz == -side else i-2*col-1
            hits += abs(j-i) > 1 and j in cuts
    return hits


def choose(faces, D, W):
    q, m = (sum(len(a) for a in masks) for masks in zip(*faces))
    den = (W+1)*(D+2*W-1)
    target = W*(q*q+2*m*m)-16*(q+2*m)*(D+2*W-1)
    for w in range(W, isqrt(W)-1, -1):
        for offset in range(2*w):
            for dz in (-1, 1):
                if den*transverse(faces, w, offset, dz) >= target:
                    return w, offset, dz
    raise AssertionError('Missing transverse average')


@cache
def tile_path(depths, count, signs):
    """Order sites in a two- or three-column tile. Each sign permits that rise."""
    if depths == (2, 3, 2) and signs == (-1, 1):
        # Keep five sites and put the other two beads in the following detour.
        return ((0, 1), (0, 0), (1, 0), (1, 1), (2, 1))
    sites = [(i, j) for i, depth in enumerate(depths) for j in range(depth)]
    final = sites[-1]

    def search(path):
        x, y = path[-1]
        if (x, y) == final:
            return path if len(path) == count else None
        for i, j in sites:
            if (i, j) in path:
                continue
            if i == x:
                if abs(j-y) != 1:
                    continue
            elif abs(i-x) != 1 or j-y not in (0, (i-x)*signs[min(i, x)]):
                continue
            found = search(path+((i, j),))
            if found:
                return found
        return None

    path = search(((0, depths[0]-1),))
    if not path:
        raise ValueError((depths, count, signs))
    return path


def build(word, tiles, k, w, offset, dz, *, order=tile_path, link=None):
    def loc(i):
        return ripple.location(i, w, offset, dz)
    x0, z0 = loc(0)
    direction = 1 if offset >= w else -1
    x0 += direction
    left, right = tiles[k][1], tiles[k+2][1]
    walk = []
    for t, (start, off, depths, count) in enumerate(tiles):
        if t == k:
            path = [(x0, j, z0) for j in range(1-depths[0], 1)]
        elif t == k+1:
            start += count-depths[-1]
            path = [(x0, j, z0) for j in range(1, depths[-1]+1)]
        else:
            side = -1 if t < k else 1
            sites = [loc(left-1-i if t < k else i-right) for i in range(off, off+len(depths))]
            signs = tuple(side*(sum(a)-sum(b)) for a, b in zip(sites, sites[1:]))
            path = [(sites[i][0], int(side > 0)+side*j, sites[i][1])
                    for i, j in order(depths, count, signs)]

        letters = start-len(walk)
        assert letters >= 0
        if not walk:
            x, y, z = path[0]
            walk.extend((x, y, z-dz*j) for j in range(-letters, 0))
        elif t == k+1:
            step = (direction, 0, 0)
            a, b = move(walk[-1], step), move(path[0], step)
            walk.extend(gap(letters, a if direction > 0 else b, a, b, step))
        elif letters and link is not None:
            walk.extend(link(t, walk[-1], path[0], word[len(walk):start]))
        elif letters:
            walk.extend(contour.route(walk[-1], path[0], letters))
        else:
            assert diff(path[0], walk[-1]) in STEPS
        walk.extend(path)
    x, y, z = walk[-1]
    walk.extend((x, y, z+dz*j) for j in range(1, len(word)-len(walk)+1))
    return walk


def slab(word):
    tiles = layout(word)
    if len(tiles) < 4:
        return [(0, 0, j) for j in range(len(word))]
    k, D, faces = split(tiles)
    return build(word, tiles, k, *choose(faces, D, 1+isqrt(word.count('H'))))


def count_test(word):
    from slab_mix import counts
    h, g, r, ell, y = counts(word)
    # u counts internal runs of exactly three H's.
    u = sum(m.start() > 0 and m.end() < len(word) and m.end()-m.start() == 3
            for m in finditer('H+', word))
    return h > 0 and (6770*h-34896*g-5625*(g-ell)+109*r-38755*y
                      +13987*(r-y-u) >= 0)


def new_class(word):
    h = word.count('H')
    return h > 0 and (count_test(word)
                      or 10**6*(4*estimate(layout(word))-3*upper(word)) >= 4*h)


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
