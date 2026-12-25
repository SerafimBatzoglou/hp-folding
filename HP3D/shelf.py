"""Pack H runs on two faces of a rectangular slab. See SHELF.md."""

from math import isqrt
from re import finditer

import release
from fold import bridge, gap, move, score, split
from scales import join

DEPTHS = range(2, 9)


def residue(k, b):
    """Cost in units of 1/(2k) edge, and whether to keep a partial tile."""
    c = 12*k-3
    t = 2*k-b
    hole = (24*k-c)*t-2*k*max(0, 2*t-3)
    return (hole, True) if b >= k and hole < c*b else (c*b, False)


def tiles(word, k):
    """Intervals of retained H letters in chain order, right end excluded."""
    for run in finditer('H+', word):
        a, b = run.span()
        rem = (b-a) % (2*k)
        for i in range(a, b-rem, 2*k):
            yield i, i+2*k
        if residue(k, rem)[1]:
            yield b-rem, b


def width(h, r, k):
    """Number of tiles per complete row."""
    return 1+isqrt((h+k*(r+1))//(8*k))


def stats(word):
    _, gs, _ = split(word)
    return (word.count('H'), sum(m > 0 for m in gs),
            sum(m > 0 and (not i or not gs[i-1]) for i, m in enumerate(gs)),
            sum(m >= 2 for m in gs))


def floor_score(h, g, r, k):
    """Uniform finite score bound in SHELF (3)."""
    if h == 0:
        return 0
    c = 12*k-3
    beta = max(residue(k, i)[0] for i in range(2*k))
    w = width(h, r, k)
    height = -(-(h+k*(r+1))//(4*k*w))
    boundary = (6*k-1)*(2*w+height)+30*k-7
    num = (c-2*k)*(h-g)-(beta-c)*r-beta
    return max(0, -(-num//(2*k))+1-boundary)


def sufficient(h, g, r, l):
    """True implies three quarters, using no pattern information beyond counts."""
    return 4*max(floor_score(h, g, r, k) for k in DEPTHS) >= 3*((20*h-8-2*g-3*(r+l))//4)


def patch(x, z, dx, side, k, size):
    """Two adjacent columns. A deeper first column needs an outward diagonal."""
    first = (size+int(dx != side))//2
    base = int(side > 0)
    return ([(x, base+side*j, z) for j in range(k-1, k-1-first, -1)] +
            [(x+dx, base+side*j, z) for j in range(k-size+first, k)])


def pieces(ts, k, w):
    """The two faces are indexed outwards from the single crossing."""
    n = (len(ts)-2)//2
    top = (n-1)//w
    for side in (-1, 1):
        order = reversed(range(n)) if side < 0 else range(n)
        for i in order:
            row, j = divmod(i, w)
            x = 2*w-1-2*j if row % 2 == 0 else 2*j
            direction = -1 if row % 2 == 0 else 1
            if side < 0:
                x, direction = x+direction, -direction
            a, b = ts[n-1-i if side < 0 else len(ts)-n+i]
            yield a, b, patch(x, top-row, direction, side, k, b-a)
        if side < 0:
            a, b = ts[n][0], ts[-n-1][1]
            yield a, a+k, [(2*w, y, top) for y in range(1-k, 1)]
            yield b-k, b, [(2*w, y, top) for y in range(1, k+1)]


def route(a, b, m):
    if a[1] != b[1]:
        return bridge(a, b, m)
    u = (0, 1 if a[1] > 0 else -1, 0)
    left, right = move(a, u), move(b, u)
    return gap(m, left if sum(b)-sum(a) == u[1] else right, left, right, u)


def pack(word, k, w, rise=0, *, select=tiles):
    """If rise > 0, reserve that many letters for a tail ending at maximum z."""
    if k < 2 or w < 1 or rise < 0:
        raise ValueError('Need k >= 2, w >= 1 and rise >= 0')
    ts = list(select(word[:max(0, len(word)-rise)], k))
    if len(ts) < 4:
        return [(0, 0, j) for j in range(len(word))]
    walk = []
    for a, b, chunk in pieces(ts, k, w):
        if walk:
            walk.extend(route(walk[-1], chunk[0], a-len(walk)))
        else:
            x, y, _ = chunk[0]
            walk.extend((x, y, j) for j in range(-a, 0))
        walk.extend(chunk)
        assert len(walk) == b
    x, y, _ = walk[-1]
    if rise:
        top = ((len(ts)-2)//2-1)//w
        dx = 1 if top % 2 else -1
        end = 2*w+1 if dx > 0 else -1
        if len(word)-len(walk) < abs(x-end)+top:
            raise ValueError('Insufficient reserved tail')
        walk.extend((a, y, 0) for a in range(x+dx, end+dx, dx))
        x = end
    dz = 1 if rise else -1
    walk.extend((x, y, dz*j) for j in range(1, len(word)-len(walk)+1))
    return walk


def shelf(word, k, local=False):
    h, _, r, _ = stats(word)
    w = width(h, r, k)
    rise = 2*w+1+h//(2*k*w) if local else 0
    return pack(word, k, w, rise)


def block(word, w, t):
    best = release.block(word, w, t)
    for k in DEPTHS:
        best = max((best, shelf(word, k, True)), key=lambda p: score(word, p))
    return best


def solve(word):
    best = release.solve(word)
    for k in DEPTHS:
        best = max((best, shelf(word, k)), key=lambda p: score(word, p))
    indices = [i for i, c in enumerate(word) if c == 'H']
    a = (max(1, (len(indices)-1).bit_length())-1).bit_length()
    size = 512
    while size <= len(indices):
        w = size >> max(3, a//2)
        t = max(1, min(size >> a, w//4))
        if w >= 2*t+6:
            other = join(word, indices, size, lambda s: block(s, w, t))
            best = max((best, other), key=lambda p: score(word, p))
        size *= 2
    return best


if __name__ == '__main__':
    import sys
    word = sys.argv[1]
    path = solve(word)
    print(score(word, path), path)
