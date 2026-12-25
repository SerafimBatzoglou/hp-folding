"""Weighted nested tokens, optimized for the number of whole contacts."""

from bisect import bisect_left, bisect_right
from capacity import double
from sparse import realize
from strip import link, reflect, score, switch, zig


def tokens(word):
    # For a fixed parity only linear distance two can give weight two.
    # The padded seam has length at least three.
    return [
        i
        for i, c in enumerate(word)
        if c == "H"
        for _ in range(2 if i >= 2 and word[i - 2] == "H" else 3)
    ]


def match(word):
    n = len(word) + 2 + len(word) % 2
    t = tokens(word)
    h = len(t)
    t += [i + n for i in t]
    # Maxima over subintervals, indexed by the left parity and pending bit.
    empty = [(0, None)] * 4
    table, trace = {}, {}
    top, root = 0, None
    for span in range(1, h):
        for i in range(h):
            j = i + span
            row = [
                x if x[0] >= y[0] else y
                for x, y in zip(
                    table.get(((i + 1) % h, span - 1), empty),
                    table.get((i, span - 1), empty),
                )
            ]
            dist = t[j] - t[i]
            if dist % 2 and dist >= 3:
                p = t[i] % 2
                a = bisect_left(t, t[i] + 3, i + 1, j)
                b = bisect_right(t, t[j] - 3, i + 1, j) - 1
                change = table.get((a % h, b - a), empty)[2 * (1 - p)]
                same = table.get(((i + 1) % h, span - 2), empty)
                for bit in (0, 1):
                    best = same[2 * p + 1 - bit]
                    if change[0] > best[0]:
                        best = change
                    value = bit + best[0]
                    key = (i, j % h, bit)
                    if value > row[2 * p + bit][0]:
                        row[2 * p + bit] = (value, key)
                        trace[key] = best[1]
                    if not bit and n - dist >= 3 and value > top:
                        top, root = value, key
                        trace[key] = best[1]
            table[i, span] = row
    pairs = []
    while root is not None:
        i, j, _ = root
        pairs.append((t[i], t[j]))
        root = trace[root]
    return top, pairs


def groups(pairs):
    out = []
    for i, j in pairs:
        if not out or (i - out[-1][0][-1]) % 2:
            out.append(([], []))
        for arm, pos in zip(out[-1], (i, j)):
            if not arm or arm[-1] != pos:
                arm.append(pos)
    return out


def possibilities(x, y, i, j, f):
    d, e = x[i], y[j]
    after = 3 if min(d, e) >= 4 else f | int(d == 2) | 2 * int(e == 2)
    yield i + 1, j + 1, after, 1, "L"
    if f & 2 and (f & 1 or d == 2):
        yield i + 1, j + 1, 2 * int(e == 2), 2, "Z"
    if f & 1 and (f & 2 or e == 2):
        yield i + 1, j + 1, int(d == 2), 2, "z"
    if d >= 4 and j + 1 < len(y) and (e == 2 or f & 2):
        yield i + 1, j + 2, 2 * int(y[j + 1] == 2), 2, "M"
    if e >= 4 and i + 1 < len(x) and (d == 2 or f & 1):
        yield i + 2, j + 1, int(x[i + 1] == 2), 2, "m"


def optimize(x, y, start=3):
    # Draw an arbitrary pair of monochromatic lists after their first rung.
    value = {(0, 0, start): 0}
    trace = {}
    for i in range(len(x)):
        for j in range(len(y)):
            for f in range(4):
                old = (i, j, f)
                if old not in value:
                    continue
                for a, b, g, bonus, code in possibilities(x, y, i, j, f):
                    nxt = (a, b, g)
                    if value.get(nxt, -1) < value[old] + bonus:
                        value[nxt] = value[old] + bonus
                        trace[nxt] = (old, code)
    key = max(value, key=value.get)
    best = value[key]
    steps = []
    while key in trace:
        new = key
        key, code = trace[key]
        i, j, f = key
        d, e = x[i], y[j]
        if code == "L":
            op = link(d, e, f)
        elif code == "Z":
            op = zig(d, e)
        elif code == "z":
            op = reflect(zig(e, d))
        elif code == "M":
            op = double(d, e, y[j + 1], f)
        else:
            flip = (f >> 1) + 2 * (f & 1)
            op = reflect(double(e, d, x[i + 1], flip))
        assert op.free == new[2]
        steps.append((new[0], new[1], op))
    return best, steps[::-1]


def weighted(word):
    n = len(word) + 2 + len(word) % 2
    bound, pairs = match(word)
    if not pairs:
        return [(i, 0) for i in range(len(word))]
    used, moves = [], []
    value = 0
    for left, right in groups(pairs):
        i, j = left[0], right[0]
        if used:
            d, e = (i - used[-1][0]) % n, (used[-1][1] - j) % n
            assert min(d, e) >= 3
            moves.append(switch(d, e))
        used.append((i, j))
        x = [(v - u) % n for u, v in zip(left, left[1:])]
        y = [(u - v) % n for u, v in zip(right, right[1:])]
        extra, steps = optimize(x, y)
        value += 1 + extra
        for a, b, op in steps:
            used.append((left[a], right[b]))
            moves.append(op)
    assert value >= bound
    walk = realize(len(word), used, moves)
    assert score(word, walk) >= value
    return walk
