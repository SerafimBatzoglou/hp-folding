"""Choose the boundaries of monochromatic groups and optimize their moves."""

from bisect import bisect_left, bisect_right
from capacity import double
from sparse import realize
from strip import link, reflect, score, switch, zig
from weighted import possibilities


def plan(word):
    n = len(word) + 2 + len(word) % 2
    pos = [i for i, ch in enumerate(word) if ch == "H"]
    h = len(pos)
    pos += [i + n for i in pos]

    # The next two gaps among H's of the current parity in either reading.
    gaps = {}
    for p in (0, 1):
        arm = [x for x in pos[:h] if x % 2 == p]
        for sign in (-1, 1):
            for k, x in enumerate(arm):
                a = arm[(k + sign) % len(arm)]
                b = arm[(k + 2 * sign) % len(arm)]
                gaps[x, sign] = ((sign * (a - x)) % n or n, (sign * (b - a)) % n or n)

    # For an interval, store maxima from a clear start for each left color.
    empty = [(0, None)] * 2
    table, exact = {}, {}
    best, root = 0, None
    for span in range(1, h):
        for t in range(h):
            i, j = pos[t], pos[t + span]
            row = [
                u if u[0] >= v[0] else v
                for u, v in zip(
                    table.get(((t + 1) % h, span - 1), empty),
                    table.get((t, span - 1), empty),
                )
            ]
            if j - i >= 3 and (j - i) % 2:
                a = bisect_left(pos, i + 3, t + 1, t + span)
                b = bisect_right(pos, j - 3, t + 1, t + span) - 1
                other, node = table.get((a % h, b - a), empty)[1 - i % 2]
                x, y = gaps[i, 1], gaps[j % n, -1]
                for f in range(4):
                    val, nxt, op = 1 + other, node, "P"
                    for u, v, g, gain, code in possibilities(x, y, 0, 0, f):
                        left, right = i + sum(x[:u]), j - sum(y[:v])
                        if left + 3 > right:
                            continue
                        key = left % n, right % n, g
                        candidate = exact[key][0] + gain
                        if candidate > val:
                            val, nxt, op = candidate, key, code
                    key = i, j % n, f
                    exact[key] = val, nxt, op
                if val > row[i % 2][0]:
                    row[i % 2] = val, key  # f = 3
                if n - (j - i) >= 3 and val > best:
                    best, root = val, key
            table[t, span] = row

    pairs, moves = [], []
    while root:
        i, j, f = root
        pairs.append((i, j))
        _, root, code = exact[root]
        if root is None:
            break
        d, e = (root[0] - i) % n, (j - root[1]) % n
        if code == "P":
            op = switch(d, e)
        elif code == "L":
            op = link(d, e, f)
        elif code == "Z":
            op = zig(d, e)
        elif code == "z":
            op = reflect(zig(e, d))
        elif code == "M":
            b = gaps[j, -1][0]
            op = double(d, b, e - b, f)
        else:
            assert code == "m"
            a = gaps[i, 1][0]
            op = reflect(double(e, a, d - a, (f >> 1) + 2 * (f & 1)))
        assert op.free == root[2]
        moves.append(op)
    return best, pairs, moves


def synced(word):
    value, pairs, moves = plan(word)
    if not pairs:
        return [(i, 0) for i in range(len(word))]
    walk = realize(len(word), pairs, moves)
    assert score(word, walk) >= value
    return walk
