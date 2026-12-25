"""Use two neighboring depths on each slab face. See CONTOUR.md."""

from math import isqrt
from re import finditer

from fold import move, score
import periodic
import shelf
import lookahead
import vacancy

WEIGHTS = (
    (141272, 0, 69416, 4880, 0, 1715, 7544),
    (0, 21175, 6545, 10780, 0, 0, 14502),
    (0, 2002, 1001, 0, 1078, 0, 1094),
    (0, 0, 5005, 770, 0, 0, 5318),
)


def decision(k, m):
    """Score, tile count, shortened columns, inner holes in last tile."""
    if m < 2:
        return 0, 0, 0, 0
    t, r = divmod(m, 2*k)
    best = ((10*k-3)*t+int(t > 0), t, 0, 0)
    if not r:
        return best
    t += 1
    d = 2*k-r
    for q in (0, min(2*t, d)):
        e = d-q
        if e > k-bool(q) or (e and k-bool(q) < 2):
            continue
        # An omitted surface site has degree at most 9 before deletion.
        cost = 9*q-max(0, q-1)+12*e-max(0, 2*e-3)
        value = (12*k-3)*t-cost-(m-1)
        best = max(best, (value, t, q, e))
    return best


def tiles(word, k):
    for run in finditer('H+', word):
        left, end = run.span()
        _, t, q, e = decision(k, end-left)
        first = 0 if q == 2*t or q % 2 else 1
        for j in range(t):
            a = k-int(first <= 2*j < first+q)
            b = k-int(first <= 2*j+1 < first+q)
            holes = e if j == t-1 else 0
            right = left+a+b-holes
            yield left, right, a, b, holes
            left = right


def patch(x, z, dx, side, tile):
    left, right, a, b, e = tile
    if e:
        assert a == b
        return shelf.patch(x, z, dx, side, a, right-left)
    base = int(side > 0)
    return ([(x, base+side*i, z) for i in reversed(range(a))]
            + [(x+dx, base+side*i, z) for i in range(b)])


def pieces(ts, w):
    n = (len(ts)-2)//2
    top = (n-1)//w
    for side in (-1, 1):
        for i in (reversed(range(n)) if side < 0 else range(n)):
            row, j = divmod(i, w)
            x = 2*w-1-2*j if row % 2 == 0 else 2*j
            dx = -1 if row % 2 == 0 else 1
            if side < 0:
                x, dx = x+dx, -dx
            tile = ts[n-1-i if side < 0 else len(ts)-n+i]
            yield tile[0], tile[1], patch(x, top-row, dx, side, tile)
        if side < 0:
            start, _, a, _, _ = ts[n]
            _, end, _, b, _ = ts[-n-1]
            yield start, start+a, [(2*w, y, top) for y in range(1-a, 1)]
            yield end-b, end, [(2*w, y, top) for y in range(1, b+1)]


def route(a, b, m):
    if a[1] == b[1] or (a[1] <= 0 < b[1]):
        return shelf.route(a, b, m)
    u = 1 if a[1] > 0 else -1
    if (b[1]-a[1])*u < 0:
        return route(b, a, m)[::-1]
    assert m >= 1 and b[1]-a[1] == u
    first = move(a, (0, u, 0))
    return [first]+shelf.route(first, b, m-1)


def width(h, r, k):
    return 1+isqrt((h+(2*k-1)*(r+1))//(8*k))


def pack(word, k, w, rise=0):
    if k < 2 or w < 1 or rise < 0:
        raise ValueError('Need k >= 2, w >= 1 and rise >= 0')
    ts = list(tiles(word[:max(0, len(word)-rise)], k))
    if len(ts) < 4:
        return [(0, 0, j) for j in range(len(word))]
    walk = []
    for left, right, path in pieces(ts, w):
        if walk:
            walk.extend(route(walk[-1], path[0], left-len(walk)))
        else:
            x, y, _ = path[0]
            walk.extend((x, y, j) for j in range(-left, 0))
        walk.extend(path)
        assert len(walk) == right
    x, y, z = walk[-1]
    if rise:
        top = ((len(ts)-2)//2-1)//w
        dx = 1 if top % 2 else -1
        end = 2*w+1 if dx > 0 else -1
        walk.extend((i, y, 0) for i in range(x+dx, end+dx, dx))
        x = end
        if dx > 0 and y == 1:
            y += 1
            walk.append((x, y, 0))
        if len(walk)+top > len(word):
            raise ValueError('Insufficient tail for ascent')
    dz = 1 if rise else -1
    walk.extend((x, y, dz*j) for j in range(1, len(word)-len(walk)+1))
    return walk


def slab(word, k, local=False):
    h, _, r, _ = shelf.stats(word)
    w = width(h, r, k)
    rise = 2*w+2+h//(2*(k-1)*w) if local else 0
    return pack(word, k, w, rise)


def boundary(h, r, k):
    w = width(h, r, k)
    amount = h+(2*k-1)*(r+1)
    height = -(-amount//(4*k*w))
    return (6*k-1)*(2*w+height)+36*k


def estimate(word, k):
    h, _, r, _ = shelf.stats(word)
    value = sum(decision(k, q.end()-q.start())[0] for q in finditer('H+', word))
    return max(0, value-boundary(h, r, k))


def direct(word, local=False):
    return max((slab(word, k, local) for k in shelf.DEPTHS), key=lambda p: score(word, p))


def sufficient(word):
    h, g, r, long = shelf.stats(word)
    upper = max(0, (20*h-8-2*g-3*(r+long))//4)
    return 4*max(estimate(word, k) for k in shelf.DEPTHS) >= 3*upper


def block(word, w, t):
    return max((lookahead.block(word, w, t), direct(word, local=True)),
               key=lambda p: score(word, p))


def fast(word):
    return vacancy.improve(word, periodic.fast(word), lambda s, w, t: direct(s), block)


def solve(word):
    import shells
    path = fast(word)
    h, g, _, _ = shelf.stats(word)
    ratio = (3, 4) if 250*g <= 37*h else (1477, 2000)
    if shells.passes(word, score(word, path), ratio):
        return path
    return shells.exact(word)
