"""A folded strip with broad rows for consecutive H's. See FLANK.md."""

from functools import cache

from fold import diff, score, split
from pivot import turn
from relay import join
from taper import solve as previous
from terraces import BAR, touch
from two_ends import expand, invert


# Width at the seam, depth, final left inset and initial right extension.
PROFILES = (
    (3, 2, 1, 0), (3, 2, 2, 1), (3, 2, 2, 2),
    (3, 4, 0, 2), (3, 4, 1, 0), (3, 4, 1, 1), (3, 4, 2, 1),
    (4, 2, 1, 1), (4, 2, 2, 1),
    (4, 4, 1, 0), (4, 4, 1, 1), (4, 4, 2, 1), (4, 4, 3, 1),
)


def profile(w, d, a, b):
    path = []
    for i in range(d+1):
        left = max(0, i-d+a)
        path.append((left, -i))
    for i in range(d, -1, -1):
        right = w-1+min(i, b)
        xs = range(path[i][0]+1, right+1)
        path.extend((x, -i) for x in xs[::1-2*(i % 2)])
    return tuple(path)


ROWS = (
    ((0, 0), (1, 0), (2, 0)),
    ((0, 0), (1, 0), (2, -1), (2, 0)),
    ((0, 0), (1, -1), (1, 0), (2, -1), (2, 0)),
    ((0, 0), (0, -1), (1, -1), (1, 0), (2, -1), (2, 0)),
) + tuple(profile(*args) for args in PROFILES)


@cache
def credits():
    """Index by next phase, predecessor and new shape, in that order."""
    extra = [tuple((x, y, 0) for x, y in row if (x, y, 0) not in BAR) for row in ROWS]
    base = [11-len(row)+touch(q, q, 0)//2+sum(touch(q, BAR, d) for d in (-1, 0, 1))
            for row, q in zip(ROWS, extra)]
    return [[[None if p and ROWS[i][-1][0] < ROWS[j][-1][0] else base[j]+touch(q, u, 1)
              for j, q in enumerate(extra)] for i, u in enumerate(extra)] for p in (0, 1)]


def plan(gs):
    """Best excess over bare rows on a real prefix, then a bare completion."""
    h = len(gs)+1
    n = len(ROWS)
    width = 1+max(map(len, ROWS))
    value = [None]*width
    value[h % width] = [[0]*n, [0]*n]
    choices = [None]*h
    table = credits()
    zeros = 0
    for t in range(h-1, -1, -1):
        zeros = zeros+1 if t < h-1 and not gs[t] else 0
        save = choices[t] = bytearray([255])*(2*n)
        cur = value[t % width] = [[0]*n, [0]*n]
        for p in (0, 1):
            for j, row in enumerate(ROWS):
                k = len(row)
                if t+k > h or (j and k > zeros+1):
                    continue
                rest = value[(t+k) % width][1-p][j]-8*k
                for i, costs in enumerate(table[p]):
                    b = costs[j]
                    if b is not None and 3*b+rest > cur[p][i]:
                        cur[p][i] = 3*b+rest
                        save[p*n+i] = j
    rows = []
    t = i = 0
    while t < h:
        i = choices[t][len(rows) % 2*n+i]
        if i == 255:
            break
        rows.append(i)
        t += len(ROWS[i])
    while t < h or len(rows) % 4 != 3:
        rows.append(0)
        t += 3
    return rows, t-h, value[0][0][0]


def layer(j, p, z):
    points = [(x, y, z) for x, y in ROWS[j]]
    if j:
        lanes = [None]*(len(points)-1)
    else:
        slots = [(x, -1, z) for x in range(4)]
        lanes = [(slots[t+1], slots[2*t], slots[2*t+1], (0, -1, 0)) for t in range(2)]
    return invert(points, lanes) if p else (points, lanes)


def side(rows, flipped):
    points, lanes = [], []
    for z, j in enumerate(rows):
        a, b = layer(j, z % 2, z)
        if z:
            lanes.append(join(points[-1], a[0], (1 if z % 2 else -1, 0, 0)))
        points.extend(a)
        lanes.extend(b)
    if flipped:
        center = (2, 1, len(rows)-1)
        points = [diff(center, q) for q in points]
        lanes = [None if s is None else tuple(diff(center, q) for q in s[:3])+
                 (diff((0, 0, 0), s[3]),) for s in lanes]
    return points, lanes


def build(rows):
    m = len(rows)//2
    low, a = side(rows[:m], False)
    high, b = side(rows[m+1:], True)
    center, c = turn(low[-1], high[0], len(ROWS[rows[m]]), m)
    return low+center+high, a+c+b


def flank(word):
    lead, gs, tail = split(word)
    h = len(gs)+1
    if h < 162:
        raise ValueError('Use the earlier folds below 162 H')
    rows, _, _ = plan(gs)
    points, lanes = build(rows)
    x, y, z = points[h-1]
    return ([(0, 0, i) for i in range(-lead, 0)] + expand(points[:h], lanes[:h-1], gs)
            + [(x, y, z-i-1) for i in range(tail)])


def solve(word):
    best = previous(word)
    if word.count('H') >= 162:
        best = max((best, flank(word)), key=lambda path: score(word, path))
    return best


if __name__ == '__main__':
    import sys
    s = sys.argv[1]
    w = solve(s)
    print(score(s, w), w)
