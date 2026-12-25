"""An odd last tile in the two-sweep slab. See VARIABLE_SLAB.md."""

from collections import Counter
from functools import cache
from math import isqrt
from re import finditer

from fold import score
import inner_slab
import odd_slab
from ridge_slots import allowance
import ripple
import run_stacks as old
from run_stacks import RATIO, passes, upper
import shells
import slab_mix
import two_sweeps

# k, L, P, S0, S1. Prices use a unit of 1/131072 of a contact.
SCALE = 131072
WEIGHTS = {
    (3, 11, 2, 3, 0): 298050,
    (4, 16, 1, 7, 0): 215030,
    (5, 12, 2, 8, 3): 74902,
    (6, 10, 2, 3, 2): 53669,
    (7, 10, 5, 6, 4): 55994,
    (8, 9, 6, 3, 3): 23661,
    (9, 11, 9, 4, 4): 30209,
    (12, 10, 11, 3, 3): 39939,
    (15, 33, 4, 1, 1): 2945,
    (16, 0, 41, 1, 1): 14076,
    (17, 4, 42, 1, 1): 23111,
    (17, 52, 8, 1, 1): 10514,
    (17, 53, 8, 1, 1): 1248,
    (18, 13, 38, 1, 1): 20748,
    (18, 38, 18, 1, 1): 746,
    (20, 28, 30, 2, 1): 22961,
}
STRIP = 112197
STEP, GROUP = 4188750, 7260270


def options(k, m):
    """Numbers of columns, cuts, inner holes, rises and first unused H."""
    for t, q, e, a, c in inner_slab.options(k, m):
        yield 2*t, q, e, a, c
    n, rem = divmod(m, k)
    if n >= 3 and n % 2:
        a = min(n-3, rem)
        yield n, 0, 0, a, int(rem > a)
    if n >= 2 and n % 2 == 0 and rem:
        n += 1
        d = k-rem
        if d <= n:
            yield n, d, 0, 0, 0
        elif n >= 5:
            yield n, n, d-n, 0, 0
        if n >= 5:
            yield n, 0, d, 0, 0


def decision(key, m):
    k, L, P, S, V = key
    penalty = 16*L*L+15*P*P+16*S*S+24*V*V
    best = (0,)*6
    for n, q, e, a, c in options(k, m):
        price = ((10*k-3)*65536-penalty)*n
        price += SCALE*(1-8*q+max(0, q-1)-11*e+max(0, 2*e-3)
                        +max(0, 2*a-1)+(q == n)-(q == 0)+a+c)
        price += 1024*L*(4*q-a-c)+3840*P*(a+c)
        price += 4096*S*min(e, 2)+6144*V*min(2, max(0, e-2))
        best = max(best, (price, n, q, e, a, c))
    return best


def plan(word, key):
    records = []
    columns = 0
    for hit in finditer('H+', word):
        _, n, q, e, a, c = decision(key, len(hit[0]))
        if n:
            records.append((hit.start(), columns, n, q, e, a, c))
            columns += n
    return records


def cuts(n, q):
    if q and q % 2 == 0 and q < n:
        return (*range(q-1), n-1)
    return range(q)


def skeleton(runs):
    """List each tile as (column offset, number of columns)."""
    result = []
    for _, off, n, _, e, _, _ in runs:
        if n % 2 and e:
            result.append((off, 3))
            off += 3
            n -= 3
        result.extend((off+i, 2) for i in range(0, n-3*(n % 2), 2))
        if n % 2:
            result.append((off+n-3, 3))
    return result


def partition(tiles):
    N = sum(t for _, t in tiles)
    # At least one regular tile on each face.
    i = min(range(1, len(tiles)-2), key=lambda b: abs(2*tiles[b+1][0]-N))
    return i, tiles[i][0], tiles[i+2][0]


@cache
def order(depths, count, signs):
    """Tile path in column, level coordinates."""
    if len(depths) == 2:
        a, b = depths
        e = a+b-count
        assert not e or a == b
        take = (count+int(signs[0] > 0))//2 if e else a
        return (tuple((0, j) for j in range(a-1, a-1-take, -1))
                +tuple((1, j) for j in range(b-count+take, b)))
    assert count == sum(depths)
    if signs[0] != signs[1]:
        # Only at a row turn. Leave unused beads for the outgoing detour.
        a, b, c = depths
        return (tuple((0, j) for j in range(a-1, -1, -1))
                +((1, 0),)+tuple((2, j) for j in range(c)))
    if min(depths) < 4:
        return odd_slab.tile_path(depths, count, signs)
    short = order(tuple(d-2 for d in depths), count-6, signs)
    raised = tuple((i, j+2) for i, j in short)
    for ix, ((a, b), (c, d)) in enumerate(zip(short, short[1:])):
        if b == d == 0:
            ring = ((0, 1), (1, 1), (2, 1), (2, 0), (1, 0), (0, 0))
            arc = tuple(ring[(a+(a-c)*j) % 6] for j in range(6))
            return raised[:ix+1]+arc+raised[ix+1:]
    raise AssertionError('No base edge')


def realize(k, runs, tiles, split, w, start, dz):
    _, left, right = split
    x, z = ripple.location(0, w, start, dz)
    cross = x+(-1 if start < w else 1), z

    def loc(i):
        if left <= i < right:
            return cross
        return ripple.location(left-1-i if i < left else i-right, w, start, dz)

    out = []
    for first, off, n, q, e, a, _ in runs:
        depth = [k]*n
        for j in cuts(n, q):
            depth[j] -= 1
        if a:
            # On a straight row put the lone rise at the appropriate end.
            def left_high(j):
                i = off+2*j+1
                if left <= i < i+1 < right:
                    return True
                return sum(loc(i+1))-sum(loc(i)) == (1 if i >= right-1 else -1)
            pairs, single = divmod(a, 2)
            early = single and not left_high(0)
            lo = 1+2*early
            for i in range(lo, lo+2*pairs):
                depth[i] += 1
            if single:
                j = 0 if early else pairs
                depth[2*j+(1 if left_high(j) else 2)] += 1
        i = 0
        while i < n:
            col, width = tiles[len(out)]
            assert col == off+i
            heights = tuple(depth[i:i+width])
            i += width
            count = sum(heights)-(e if i == n else 0)
            out.append((first, col, heights, count))
            first += count
    return out


def masks(k, runs, split):
    _, left, right = split
    faces = [(set(), set(), set()) for _ in range(2)]
    holes = [[(set(), set()) for _ in range((k+1)//2)] for _ in range(2)]
    bias = []
    Q = A = C = F = 0
    U = [0]*((k+1)//2)

    def position(i):
        if i < left:
            return 0, left-1-i
        if i >= right:
            return 1, i-right
        return None, None

    def mark(i, label):
        face, j = position(i)
        if face is not None:
            faces[face][label].add(j)

    for ix, (first, off, n, q, e, a, c) in enumerate(runs):
        Q += q
        A += a
        C += c
        for i in cuts(n, q):
            mark(off+i, 0)
        for i in range(1, a+1):
            mark(off+i, 1)
            mark(off+i+a%2, 2)
        for level in range((e+1)//2):
            for j in range(inner_slab.holes(e, level)):
                U[level] += 1
                for parity in (0, 1):
                    face, i = position(off+n-2+(j ^ parity))
                    if face is not None:
                        holes[face][level][parity].add(i)
        if c and ix+1 < len(runs):
            nxt, _, _, qnext, _, _, _ = runs[ix+1]
            flip = int(qnext > 0 and nxt-(first+k*n+a) == 2)
            F += flip
            if off+n < left or off+n > right:
                mark(off+n-1, 1)
                mark(off+n-1+flip, 2)
                if not flip:
                    bias.append((position(off+n-1)[1], -1))
    N = runs[-1][1]+runs[-1][2]
    target = two_sweeps.square(Q, 2*Q-A-2*C, A, F, U)
    return faces, holes, bias, N, 2*target


def slab(word, key, *, local=False):
    h = word.count('H')
    k = key[0]
    W = 1+isqrt(h//(4*k))
    reserve = W+10+2*h//((k-1)*isqrt(W)) if local else 0
    prefix = word[:max(0, len(word)-reserve)]
    runs = plan('P'*min(reserve, len(prefix))+prefix[reserve:], key)
    tiles = skeleton(runs)
    if len(tiles) < 4:
        return [(0, 0, j) for j in range(len(word))]
    split = partition(tiles)
    faces, holes, bias, N, target = masks(k, runs, split)
    w, start, dz = two_sweeps.choose(faces, holes, bias, W, N, target)
    placed = realize(k, runs, tiles, split, w, start, dz)
    path = odd_slab.build(word, placed, split[0], w, start, dz, order=order)
    if not local:
        return path
    last_z = ripple.location(N-split[2]-1, w, start, dz)[1]
    while path[-1][2] != last_z:
        path.pop()
    x, y, z = path[-1]
    dx = -1 if z % 2 else 1
    end = w+1 if dx > 0 else -2
    path.extend((j, y, z) for j in range(x+dx, end+dx, dx))
    if y == 1:
        y = 2
        path.append((end, y, z))
    path.extend((end, y, z-dz*j) for j in range(1, len(word)-len(path)+1))
    return path if dz < 0 else [(-x, -y, -z) for x, y, z in path]

def best(word):
    """Largest predicted slab price, with its depth and tangent parameters."""
    hist = Counter(len(m[0]) for m in finditer('H+', word))
    return max((sum(n*decision(key, m)[0] for m, n in hist.items()), key)
               for key in WEIGHTS)


def block(word, w, t):
    candidate = slab(word, best(word)[1], local=True)
    return max((candidate, old.block(word, w, t)), key=lambda p: score(word, p))


def comparison(word):
    h, g, r, ell, y = slab_mix.counts(word)
    value, key = best(word)
    strip = old.lower(old.counts(word))
    # Analytic test in millionths of a contact times 200, before end losses.
    mixed = (200*(STEP*(h-g)-GROUP*r+(GROUP-STEP)*y)
             +STRIP*(720*h-75*g-112*r))
    bound = 20*h-2*g-3*(r+ell)-allowance(g, r, ell)
    price = max(mixed*SCALE, 10**6*max(200*value, SCALE*strip))
    return h > 0 and 2*price >= SCALE*(75*10**6*bound+400*h), key, strip*SCALE > 200*value


def new_class(word):
    return comparison(word)[0]


def covered(word):
    return new_class(word) or old.covered(word)


def fast(word):
    h = word.count('H')
    if h < 512:
        return old.fast(word)
    accepted, key, prefer_strip = comparison(word)
    if not accepted:
        return old.fast(word)
    candidate = old.direct(word) if prefer_strip and h >= old.MINIMUM else slab(word, key)
    if passes(word, score(word, candidate), (3, 4)):
        return candidate
    return max((candidate, old.fast(word)), key=lambda p: score(word, p))


def solve(word):
    walk = fast(word)
    value = score(word, walk)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return walk
    return shells.exact(word)
