"""Nested rungs with arbitrary skipped positions, hooks and two partners."""

from bisect import bisect_left, bisect_right
from capacity import double
from strip import Move, link, mirror, reflect, switch, path, score, zig
from sparse import realize
from detour import hook
from hook_credit import draw as draw_hook


def plan(word, *, extended=False):
    # Tables are indexed by H ranks. Store both copies of positions for
    # interval lookup. A table key uses the first copy of its first rank.
    n = len(word) + 2 + len(word) % 2
    pos = [i for i, c in enumerate(word) if c == "H"]
    h = len(pos)
    pos += [i + n for i in pos]
    if not h:
        return 0, [], []
    hs = set(pos)
    homes = [[i for i in pos if i % 2 == p] for p in range(2)]
    table = {}
    trace = {}
    best = 0
    root = None

    # First such site at or beyond the given distance, in the arm's reading.
    def advance(i, s, w):
        arr = homes[(i + w) % 2]
        if s == 1:
            a = bisect_left(arr, i + w)
            return arr[a] - i if a < len(arr) else n + 1
        a = bisect_right(arr, i - w)
        return i - arr[a - 1] if a else n + 1

    empty = [(0, None, None)] * 4
    for span in range(1, h):
        for t in range(h):
            jrank = t + span
            i, j = pos[t], pos[jrank]
            acc = [
                max(x, y)
                for x, y in zip(
                    table.get(((t + 1) % h, span - 1), empty),
                    table.get((t, span - 1), empty),
                )
            ]
            if (j - i) % 2 and j - i >= 3:

                def query(d, e, free, bonus, mode, left=0, right=0):
                    # Seek any subsequent rung in a rectangle of two inward advances.
                    nonlocal value, choice
                    if d + e + 3 > j - i:
                        return
                    a = bisect_left(pos, i + d, t + 1, jrank)
                    b = bisect_right(pos, j - e, t + 1, jrank) - 1
                    if b <= a:
                        return
                    v, x, y = table[a % h, b - a][2 * free + (i + d) % 2]
                    if v and 1 + bonus + v > value:
                        value = 1 + bonus + v
                        choice = (x, y, free, mode, left, right)

                a3, b3 = advance(i, 1, 3), advance(j, -1, 3)
                a2, b2 = advance(i, 1, 2), advance(j, -1, 2)
                for f in (0, 1):
                    value = 1
                    choice = None
                    query(2, 2, f, 0, "L")
                    query(4, 4, 1, 0, "L")
                    # A straight two-step climb also restores both rays.
                    # The general rectangle query can only promise retention.
                    if extended and not f and j-i >= 7:
                        key = ((i+2)%n, (j-2)%n, 1)
                        if key in trace and 1 + trace[key][0] > value:
                            value = 1 + trace[key][0]
                            choice = (*key, "L", 0, 0)
                    query(3, 3, 1, 0, "P")
                    if f:
                        query(2, 2, 0, 1, "Z")
                        # Height one, paying separately for the sides of length >=3.
                        query(1, 1, 0, 0, "B")
                        query(3, 1, 0, 1, "B")
                        query(1, 3, 0, 1, "B")
                        query(3, 3, 0, 2, "B")
                    if f or extended:
                        # A near hook preserves clear. A far hook works from
                        # spent and promises nothing about the final rays.
                        for a, b in ((a3, 0), (0, b3), (a3, b3)):
                            query(
                                a + 3 if a else 4,
                                b + 3 if b else 4,
                                f,
                                3 if a and b else 1,
                                "H" if f else "F",
                                a,
                                b,
                            )
                    # Two actual consecutive residues on both sides clear the rays.
                    if i + 1 in hs and j - 1 in hs and j - i >= 5:
                        key = ((i + 1) % n, (j - 1) % n, 1)
                        if key in trace and 1 + trace[key][0] > value:
                            value = 1 + trace[key][0]
                            choice = (*key, "P", 0, 0)
                    # Extra Y on either arm. The d=4 move needs a free Y ray
                    # unless the first Y is just two steps away.
                    query(4 if f or b2 == 2 else 6, b2 + 2, 0, 1, "M", 0, b2)
                    query(a2 + 2, 4 if f or a2 == 2 else 6, 0, 1, "M", a2, 0)
                    query(5, b3 + 2, 0, 1, "M", 0, b3)
                    query(a3 + 2, 5, 0, 1, "M", a3, 0)
                    k = 2 * f + i % 2
                    key = (i, j % n, f)
                    trace[key] = (value, choice)
                    if value > acc[k][0]:
                        acc[k] = (value, i, j % n)
                    if f and n - (j - i) >= 3 and value > best:
                        best = value
                        root = key
            table[t, span] = acc

    pairs = []
    steps = []
    while root:
        i, j, f = root
        pairs.append((i, j))
        _, node = trace[root]
        if not node:
            break
        x, y, g, k, a, b = node
        d, e = (x - i) % n, (j - y) % n
        if k == "P":
            op = switch(d, e)
        elif k == "B":

            def low(v):
                t = (v - 1) // 2
                return path((0, 0), (-t, 0), (-t, 1), (0, 1))

            op = Move(low(d), mirror(low(e)), 0, "B")
        elif k == "L":
            op = link(d, e, 3 * f)
        elif k == "Z":
            op = zig(d, e)
        elif k == "M":
            op = (
                double(d, b, e - b, 3 * f) if b else reflect(double(e, a, d - a, 3 * f))
            )
        elif k == "F":
            bits = int(bool(a)) + 2 * int(bool(b))
            op = draw_hook(d, e, (bits, 0), a, b)
        else:
            assert k == "H"
            op = Move(
                hook(d, e, a).left if a else link(d, e, 0).left,
                mirror(hook(e, d, b).left) if b else link(d, e, 0).right,
                3,
                "H",
            )
        assert not g or op.free == 3
        steps.append(op)
        root = (x, y, g)
    return best, pairs, steps


def chain(word, *, extended=False):
    v, pairs, steps = plan(word, extended=extended)
    if not pairs:
        return [(i, 0) for i in range(len(word))]
    walk = realize(len(word), pairs, steps)
    assert score(word, walk) >= v
    return walk
