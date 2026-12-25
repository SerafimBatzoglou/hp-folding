"""Turn exterior ladders to make folded strips usable inside axial joins."""

import borrow
import diagonal
import inlay
import pivot
from fold import gap, ladder, move, score, split
from scales import join

GUARD = 100


def bend(a, b, vector):
    """Two prefixes excluding their tips, two new tips and a common direction."""
    # Use j = -y on the near side, j = y-1 on the far side.
    # The one cap join crossing both faces bends to the near side.
    near = min(a[1], b[1]) <= 0
    out = -1 if near else 1
    def depth(p):
        return -p[1] if near else p[1]-1

    direction = (0, out, 0)
    horizontal = vector[1] == 0
    bottom = max(depth(a), depth(b)) if horizontal else 32

    def leg(p):
        j = depth(p)
        steps = 64-j-vector[0]*p[0] if horizontal else bottom-j
        tip = move(p, vector, steps)
        extra = bottom-j if horizontal else 0
        prefix = [move(p, vector, i) for i in range(steps)]
        prefix.extend(move(tip, direction, i) for i in range(extra))
        return prefix, move(tip, direction, extra)
    left, u = leg(a)
    right, v = leg(b)
    return left, right, u, v, direction


def detour(m, spec):
    if not m:
        return []
    one, a, b, direction = spec
    if m == 1 or not direction[0]:
        return gap(m, *spec)
    left, right, u, v, axis = bend(a, b, direction)
    remaining = m-len(left)-len(right)
    if remaining < 2:
        return ladder(m, a, b, direction)
    return left+ladder(remaining, u, v, axis)+right[::-1]


def stripped(gs):
    """The PIVOT walk with all abscissas in [-65,65]."""
    rows, _, _ = pivot.plan(gs)
    points, lanes = pivot.build(gs, rows)
    result = [points[0]]
    for m, lane, site in zip(gs, lanes, points[1:]):
        result.extend(detour(m, lane))
        result.append(site)
    return result


def ports(word, builder=stripped, minimum=99):
    """Use 100 H's at each end of an H-to-H core as space for the two ports."""
    indices = [i for i, c in enumerate(word) if c == 'H']
    if len(indices) < 2*GUARD+minimum:
        raise ValueError('Too few H sites for the guarded strip')
    i, j = indices[GUARD], indices[-GUARD-1]
    _, gs, _ = split(word[i:j+1])
    middle = builder(gs)

    def arm(site, n, sign):
        x, y, z = site
        return ([(x, y, z-k) for k in range(1, z+2)]
                +[(x+sign*k, y, -1) for k in range(1, n-z)])

    before = arm(middle[0], i, -1)
    after = arm(middle[-1], len(word)-1-j, 1)
    return [(z, y, x) for x, y, z in before[::-1]+middle+after]


def block(word, w, t):
    return max((borrow.block(word), diagonal.diagonal(word, w, t), ports(word)),
               key=lambda path: score(word, path))


def solve(word):
    best = inlay.solve(word)
    indices = [i for i, c in enumerate(word) if c == 'H']
    a = (max(1, (len(indices)-1).bit_length())-1).bit_length()
    size = 512
    while size <= len(indices):
        w = size >> max(3, a//2)
        t = max(1, min(size >> a, w//4))
        if w >= 2*t+6:
            other = join(word, indices, size, lambda s: block(s, w, t))
            best = max((best, other), key=lambda path: score(word, path))
        size *= 2
    return best


if __name__ == '__main__':
    import sys
    s = sys.argv[1]
    walk = solve(s)
    print(score(s, walk), walk)
