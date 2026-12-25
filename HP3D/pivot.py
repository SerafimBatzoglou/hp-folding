"""One replacement row at the turn, with bare rows at the end. See PIVOT.md."""

from fractions import Fraction
from math import isqrt
from fold import STEPS, score, split
from relay import join, piece, values
from special import assign, site
from switches import choose, menu, shapes
from transverse import construct
from two_ends import cap, expand, reverse
from drift import solve as previous


def plan(gs):
    """Maximize 3 sum b - 8 times consumed H's over all real prefixes."""
    h, n = len(gs) + 1, len(shapes())
    value = [None] * 15
    value[h % 15] = [[0] * n for _ in (0, 1)]
    steps = [None] * h
    bits = 0
    for i in reversed(range(h)):
        bits = (2 * bits + int(i + 1 < h and gs[i] > 0)) & 8191
        table = value[i % 15] = [[0] * n for _ in (0, 1)]
        saved = steps[i] = bytearray([255]) * (2 * n)
        for p, best in enumerate(table):
            costs = values(p, True)
            for j, k in menu(bits):
                if i + k > h:
                    continue
                suffix = value[(i + k) % 15][1 - p][j] - 8 * k
                for a, b in enumerate(costs[j]):
                    if b is not None and 3 * b + suffix > best[a]:
                        best[a] = 3 * b + suffix
                        saved[p * n + a] = j
    result = []
    i = a = 0
    while i < h:
        j = steps[i][(len(result) % 2) * n + a]
        if j == 255:
            break
        result.append(j)
        a = j
        i += len(shapes()[j][1])
    stop = i
    while i < h or len(result) % 4 != 3:
        result.append(0)
        i += 3
    return result, stop, i - h


def turn(left, right, t, m):
    """Connector including both links to the layer just below."""
    q, s = cap(t, m)
    d = (1, 0, 0)
    return q, [join(left, q[0], d)] + s + [reverse(join(right, q[-1], d))]


def build(gs, rows):
    records = []
    i = 0
    for j in rows:
        k = len(shapes()[j][1])
        flags = gs[i : i + k - 1]
        x = sum(1 << u for u, t in enumerate(flags) if t)
        y = sum(1 << u for u, t in enumerate(flags) if t > 1)
        records.append((j, choose(j, x, y)))
        i += k
    m = len(rows) // 2
    low, a = piece(records[:m], False, True)
    high, b = piece(records[m + 1 :], True, True)
    t = len(shapes()[rows[m]][1])
    center, c = turn(low[-1], high[0], t, m)
    return low + center + high, a + c + b


def pivot(s):
    lead, gs, tail = split(s)
    h = len(gs) + 1
    if h < 99:
        raise ValueError('Use the earlier folds below 99 H')
    rows, _, _ = plan(gs)
    points, specs = build(gs, rows)
    x, y, z = points[h - 1]
    return (
        [(0, 0, t) for t in range(-lead, 0)]
        + expand(points[:h], specs[: h - 1], gs)
        + [(x, y, z - 1 - t) for t in range(tail)]
    )


def stations(gs):
    """Flag H stations with one, internal P stations with zero."""
    routes = assign(gs)
    hmask = bytearray([1])
    i = 0
    for g in gs:
        if g and routes[i][0] == 0:
            hmask.append(0)
            i += 1
        hmask.append(1)
        i += 1
    assert len(routes) == i
    return routes, hmask


def means(hmask):
    """Offset means of a lower bound on the geometric H edge count."""
    m, h = len(hmask), sum(hmask)
    d = m - h
    limit = min(isqrt(h), m // 4)
    holes = int.from_bytes(bytes(1 - x for x in hmask), 'little')
    pairs = [0]
    for j in range(1, 4 * limit):
        pairs.append(pairs[-1] + (holes & (holes >> (8 * j))).bit_count())
    for w in range(2, limit + 1):
        extra = pairs[2 * w] - pairs[2 * w - 1]
        shared = pairs[2 * w - 1] + pairs[4 * w - 1] + (w - 1) * extra
        yield Fraction((9 * w - 5) * (h - d) - 12 * w * w + 3 * w + 2 + shared, 2 * w), w


def counts(hmask, w):
    """Count edges to earlier H's by the starting residue of the snake."""
    period = 4 * w
    index = {site(i, w): i for i in range(-period, period)}
    back = []
    for i in range(period):
        x, y, z = site(i, w)
        back.append(tuple(i - j for a, b, c in STEPS if (j := index.get((x + a, y + b, z + c), i)) < i))
    for t in range(period):
        total = 0
        for i, real in enumerate(hmask):
            if real:
                for d in back[(t + i) % period]:
                    if i >= d:
                        total += hmask[i - d]
        yield total, t


def shared(s):
    lead, gs, tail = split(s)
    if len(gs) < 15:
        raise ValueError('Use the earlier folds below 16 H')
    routes, mask = stations(gs)
    _, w = max(means(mask))
    _, t = max(counts(mask, w))
    slots = {}
    for i, (m, shift) in enumerate(routes):
        if m >= 2:
            a, k = divmod(t + i, w)
            slots[i] = (a, k + shift)
    return construct(lead, [m for m, _ in routes], tail, w, t, slots)


def solve(s):
    best = previous(s)
    if s.count('H') >= 16:
        best = max((best, shared(s)), key=lambda w: score(s, w))
    if s.count('H') >= 99:
        return max((best, pivot(s)), key=lambda w: score(s, w))
    return best


if __name__ == '__main__':
    import sys

    s = sys.argv[1]
    w = solve(s)
    print(score(s, w), w)
