"""Optimize the placement of rigid triangular layers. See RIGID_LAYERS.md."""

from itertools import permutations

from fold import score

IDENTITY = (0, 1, 2)
PERMS = tuple(permutations(IDENTITY))
SIGNS = (1, -1)
DOWN = ((-1, 0, 0), (0, -1, 0), (0, 0, -1))


def permute(p, order):
    return p[order[0]], p[order[1]], p[order[2]]


def add(a, b):
    return a[0]+b[0], a[1]+b[1], a[2]+b[2]


def sub(a, b):
    return a[0]-b[0], a[1]-b[1], a[2]-b[2]


def relative(p, origin, sign):
    return sub(p, origin) if sign == 1 else sub(origin, p)


def interface(xyz, bonds, lower, upper):
    """Best reward for each sign pair in a lower-layer frame.

    The first bond fixes the translation up to a choice of three steps.
    A record gives the relative permutation and the upper origin (the
    image of its zero vector) in the lower frame.
    """
    i, j = bonds[0]
    table = {}
    for a in SIGNS:
        below = {relative(xyz[k], xyz[i], a) for k in lower}
        left = [relative(xyz[k], xyz[i], a) for k, _ in bonds]
        for b in SIGNS:
            above = [relative(xyz[k], xyz[j], b) for k in upper]
            right = [relative(xyz[k], xyz[j], b) for _, k in bonds]
            best = -1
            for order in PERMS:
                for step in DOWN:
                    for x, y in zip(left, right):
                        if sub(add(permute(y, order), step), x) not in DOWN:
                            break
                    else:
                        value = 0
                        for y in above:
                            x, y0, z = add(permute(y, order), step)
                            value += ((x+1, y0, z) in below) + ((x, y0+1, z) in below)
                            value += (x, y0, z+1) in below
                        if value > best:
                            best = value
                            # upper = order(b * point) + shift, in the frame
                            # in which lower = a * point
                            shift = add(relative(xyz[i], (0, 0, 0), a), step)
                            shift = sub(shift, permute(relative(xyz[j], (0, 0, 0), b), order))
                            table[a, b] = value, order, shift
    return table


def optimize(word, walk, axis=2):
    """Keep one A3 coordinate fixed, allowing all triangular lattice isometries."""
    if axis not in range(4):
        raise ValueError("Choose one of the four A3 coordinates")
    score(word, walk)
    if not walk:
        return []
    levels, xyz = [], []
    for p in walk:
        q = (*p, -sum(p))
        levels.append(q[axis])
        xyz.append(q[:axis]+q[axis+1:])
    z0, z1 = min(levels), max(levels)
    if z0 == z1:
        return list(walk)
    hs = [[] for _ in range(z1-z0+1)]
    links = [[] for _ in range(z1-z0)]
    for i, z in enumerate(levels):
        if word[i] == 'H':
            hs[z-z0].append(i)
        if i and z != levels[i-1]:
            a, b = (i-1, i) if z > levels[i-1] else (i, i-1)
            links[levels[a]-z0].append((a, b))
    history = []
    dp = {1: 0, -1: 0}
    for k, bonds in enumerate(links):
        table = interface(xyz, bonds, hs[k], hs[k+1])
        nxt, pred = {}, {}
        for (a, b), (value, order, shift) in table.items():
            if a in dp and dp[a]+value > nxt.get(b, -1):
                nxt[b] = dp[a]+value
                pred[b] = a, order, shift
        history.append(pred)
        dp = nxt
    signs = [max(dp, key=dp.get)]
    trace = []
    for pred in reversed(history):
        a, order, shift = pred[signs[-1]]
        signs.append(a)
        trace.append((order, shift))
    signs.reverse()
    # A signed permutation needs a translation of sum (sign-1)*z.
    frames = [(IDENTITY, ((signs[0]-1)*z0, 0, 0))]
    for order, shift in reversed(trace):
        prev, base = frames[-1]
        frames.append((permute(order, prev), add(base, permute(shift, prev))))
    out = []
    for z, p in zip(levels, xyz):
        order, shift = frames[z-z0]
        q = add(permute(relative(p, (0, 0, 0), signs[z-z0]), order), shift)
        out.append((q[:axis]+(z,)+q[axis:])[:3])
    return out


def refine(word, walk):
    """Maximum over four separate optimizations of this same input walk."""
    return max((optimize(word, walk, i) for i in range(4)),
               key=lambda p: score(word, p))
