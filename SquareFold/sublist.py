"""Optimize nested contacts with arbitrary skips and independent outer rays."""

from bisect import bisect_left, bisect_right
from capacity import double
from detour import hook
from sparse import realize
from strip import Move, link, mirror, reflect, score, switch, zig


def plan(word):
    n = len(word) + 2 + len(word) % 2
    pos = [i for i, c in enumerate(word) if c == "H"]
    h = len(pos)
    pos += [i + n for i in pos]
    sites = set(pos)
    colors = [[x for x in pos if x % 2 == p] for p in (0, 1)]

    def first(i, side, d):
        # Earliest H with distance at least d and of that parity.
        arm = colors[(i + d) % 2]
        if side == 1:
            k = bisect_left(arm, i + d)
            return arm[k] - i if k < len(arm) else n + 1
        k = bisect_right(arm, i - d)
        return i - arm[k - 1] if k else n + 1

    # Values include the anchored rung. Each nonempty maximum is a
    # (score, i, j, ray mask) tuple, with i and j physical positions mod n.
    empty = [(0,)] * 20
    table, trace = {}, {}
    best = (0,)
    for span in range(1, h):
        for t in range(h):
            end = t + span
            i, j = pos[t], pos[end]
            drop_l = table.get(((t + 1) % h, span - 1), empty)
            drop_r = table.get((t, span - 1), empty)
            # 0..7 ordinary, 8..11 penultimate partner required,
            # 12..15 left fixed, 16..19 right fixed.
            row = [max(x, y) for x, y in zip(drop_l[:12], drop_r)]
            row += drop_r[12:16] + drop_l[16:20]
            if (j - i) % 2:
                value = [int(j - i >= 3)] * 4
                choice = [None] * 4

                def offer(req, d, e, g, gain, code, fixed=0, close=False, mid=0):
                    # req is the required input mask. g is a guaranteed output
                    # mask. A short final gap of a double uses the close table.
                    if d + e + 1 > j - i:
                        return
                    a = bisect_left(pos, i + d, t + 1, end)
                    b = bisect_right(pos, j - e, a, end) - 1
                    if b <= a:
                        return
                    if fixed & 1 and pos[a] != i + d:
                        return
                    if fixed & 2 and pos[b] != j - e:
                        return
                    if fixed == 3:
                        key = (pos[a] % n, pos[b] % n, g)
                        v = (trace[key][0], *key)
                    else:
                        if fixed:
                            k = 8 + 4 * fixed + g
                        elif close:
                            k = 6 + 2 * g + (i + d) % 2
                        else:
                            k = 2 * g + (i + d) % 2
                        v = table[a % h, b - a][k]
                    if len(v) == 1:
                        return
                    for f in masks[req]:
                        if gain + v[0] > value[f]:
                            value[f] = gain + v[0]
                            choice[f] = (v[1:], code, mid)

                # Odd switches, including the extra edges of a one-row switch.
                offer(0, 3, 3, 3, 1, "P")
                offer(0, 1, 1, 3, 1, "P", fixed=3)
                offer(1, 3, 1, 2, 2, "P", fixed=2)
                offer(2, 1, 3, 1, 2, "P", fixed=1)
                offer(3, 3, 3, 0, 3, "B")
                # L preserves available rays. A short side restores its ray.
                offer(0, 4, 4, 3, 1, "L")
                for f in range(4):
                    offer(f, 2, 2, f, 1, "L")
                offer(0, 2, 2, 1, 1, "L", fixed=1)
                offer(0, 2, 2, 2, 1, "L", fixed=2)
                offer(2, 2, 2, 3, 1, "L", fixed=1)
                offer(1, 2, 2, 3, 1, "L", fixed=2)
                offer(0, 2, 2, 3, 1, "L", fixed=3)
                for side, code in [(2, "Z"), (1, "z")]:
                    for fix in (0, 3 - side):
                        req = 3 - fix
                        offer(req, 2, 2, 0, 2, code, fixed=fix)
                        offer(req, 2, 2, side, 2, code, fixed=fix | side)
                u, v = first(i, 1, 3), first(j, -1, 3)
                offer(1, u + 3, 4, 3, 2, "H", mid=(u, 0))
                offer(2, 4, v + 3, 3, 2, "H", mid=(0, v))
                offer(3, u + 3, v + 3, 3, 4, "H", mid=(u, v))
                # Two partners. For a spent output take the earliest admissible
                # first partner. To restore its ray, place it two before the end.
                for side, x, y in [(2, first(j, -1, 2), v), (1, first(i, 1, 2), u)]:
                    code = "M" if side == 2 else "m"
                    for req, d, before in [(side, 4, x), (0, 6, x), (0, 5, y)]:
                        e = before + 2
                        a, b = (d, e) if side == 2 else (e, d)
                        offer(req, a, b, 0, 2, code, mid=before)
                        offer(req, a, b, side, 2, code, close=True)
                    if x == 2:
                        offer(0, 4, 4, 0, 2, code, mid=2)
                        offer(0, 4, 4, side, 2, code, fixed=side, mid=2)

                for f in range(4):
                    key = (i, j % n, f)
                    trace[key] = value[f], choice[f]
                    v = (value[f], *key)
                    k = 2 * f + i % 2
                    row[k] = max(row[k], v)
                    row[12 + f] = max(row[12 + f], v)
                    row[16 + f] = max(row[16 + f], v)
                    if (f == 1 and (i - 2) % n in sites) or (
                        f == 2 and (j + 2) % n in sites
                    ):
                        row[6 + k] = max(row[6 + k], v)
                    if f == 3:
                        penalty = int(n - (j - i) == 1)
                        best = max(best, (v[0] - penalty, *key))
            table[t, span] = row

    pairs, moves = [], []
    key = best[1:]
    while key:
        i, j, f = key
        pairs.append((i, j))
        _, step = trace[key]
        if step is None:
            break
        key, code, mid = step
        d, e = (key[0] - i) % n, (j - key[1]) % n
        op = build(code, d, e, f, mid)
        assert op.free & key[2] == key[2]
        moves.append(op)
    return best[0], pairs, moves


masks = [(0, 1, 2, 3), (1, 3), (2, 3), (3,)]


def build(code, d, e, f, mid):
    if code == "P":
        return switch(d, e)
    if code == "B":
        # Both odd lengths >= 3. Use the low paths from the mixed switch.
        return Move(switch(d, 1).left, switch(1, e).right, 0, "B")
    if code == "L":
        return link(d, e, f)
    if code == "Z":
        return zig(d, e)
    if code == "z":
        return reflect(zig(e, d))
    if code == "H":
        a, b = mid
        return Move(
            hook(d, e, a).left if a else link(d, e, 0).left,
            mirror(hook(e, d, b).left) if b else link(d, e, 0).right,
            3,
            "H",
        )
    if code == "M":
        y = mid or e - 2
        return double(d, y, e - y, f)
    assert code == "m"
    x = mid or d - 2
    return reflect(double(e, x, d - x, 2 * (f & 1) + (f >> 1)))


def sublist(word):
    value, pairs, moves = plan(word)
    if not pairs:
        return [(i, 0) for i in range(len(word))]
    vertices = realize(len(word), pairs, moves)
    assert score(word, vertices) >= value
    return vertices
