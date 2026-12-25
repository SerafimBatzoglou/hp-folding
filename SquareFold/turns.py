"""Nested doubles with a horizontal or vertical final contact."""

from bisect import bisect_left, bisect_right
from capacity import double
from strip import cap, mirror, path, rise, score, switch


def step(vertical, change, d, e):
    """Paths to X and to the two Y's, relative to the old X.

    When horizontal the old X is left. When vertical the old X is
    on the right arm below Y. Reflect across x=0 for the other case.
    """
    if change:
        assert min(d, e) >= 3 and d % 2 == e % 2 == 1
    else:
        assert d >= 4 and e >= 2 and d % 2 == e % 2 == 0
    if not vertical:
        if not change:
            op = double(d, e, 2, 2)
            return op.left, op.right
        op = switch(e, d)
        return op.right, op.left + [(0, 4), (1, 4)]

    # Old X=(0,0), Y=(0,1). The right-hand rays on both rows are empty.
    top = rise(d - 1 if change else e, False)[0]
    top = [(x, y + 1) for x, y in top]
    a = ((e - 1) if change else (d - 2)) // 2
    low = path((0, 0), (a, 0), (a, 1), (1, 1), (1, 2))
    if change:
        return top + [(1, 3)], low + [(2, 2), (2, 3)]
    return low + [(1, 3)], top + [(0, 4), (1, 4)]


def draw(word, seq):
    """Each entry is (X on forward arm, X position, first Y position)."""
    if not seq:
        return [(i, 0) for i in range(len(word))]
    n = len(word) + 2 + len(word) % 2
    sites = [None] * n

    def put(i, z):
        assert sites[i] is None
        sites[i] = z

    left, x, y = seq[0]
    sign = 1 if left else -1
    a = ((sign * (x - y)) % n - 1) // 2
    assert a >= 1
    lower = [(0, 0)] + path((0, 0), (-a, 0), (-a, -1), (1, -1), (1, 0))
    if not left:
        lower = mirror(lower)
    for k, z in enumerate(lower):
        put((x - sign * k) % n, z)
    y = (y - 2 * sign) % n
    vertical = False
    for new_left, X, Y in seq[1:]:
        change = new_left != left
        new_sign = 1 if new_left else -1
        i, j = (y, x) if change else (x, y)
        d = (new_sign * (X - i)) % n
        e = (new_sign * (j - Y)) % n
        px, py = step(vertical, change, d, e)
        assert len(px) == d and len(py) == e + 2
        u, v = sites[x]
        reflect = -sign if vertical else sign
        for start, inc, arm in ((i, new_sign, px), (j, -new_sign, py)):
            for k, (a, b) in enumerate(arm, 1):
                put((start + inc * k) % n, (u + reflect * a, v + b))
        x, y = X, (Y - 2 * new_sign) % n
        left, sign = new_left, new_sign
        vertical ^= change

    # Connect X to the final Y across the unused inside interval.
    length = (sign * (y - x)) % n
    assert length >= 3 and length % 2
    u, v = sites[x]
    for k, (a, b) in enumerate(cap(length)[:-1], 1):
        z = (u - sign * b, v + a) if vertical else (u + sign * a, v + b)
        put((x + sign * k) % n, z)
    assert None not in sites
    return sites[: len(word)]


def plan(word, p):
    """Maximize the number of nested X vs (Y,Y) groups with X parity p."""
    n = len(word) + 2 + len(word) % 2
    pos = [i for i, c in enumerate(word) if c == "H"]
    h = len(pos)
    pos += [i + n for i in pos]
    hs = set(pos)
    table, trace = {}, {}
    empty = [(0, None)] * 2
    best, root = 0, None
    for span in range(1, h):
        for t in range(h):
            i, j = pos[t], pos[t + span]
            row = [a if a[0] >= b[0] else b for a, b in zip(
                table.get(((t + 1) % h, span - 1), empty),
                table.get((t, span - 1), empty),
            )]
            if (j - i) % 2 and j - i >= 5:
                left = i % 2 == p
                if (j - 2 if left else i + 2) in hs:
                    # Both outside indices advance >=4 in the same orientation.
                    same = 0, None
                    change = 0, None
                    for flip in (False, True):
                        d, e = (3, 5) if flip else (4, 4)
                        if not left:
                            d, e = e, d
                        lo = bisect_left(pos, i + d, t + 1, t + span)
                        hi = bisect_right(pos, j - e, t + 1, t + span) - 1
                        cand = table.get((lo % h, hi - lo), empty)[left ^ flip]
                        if flip:
                            change = cand
                        else:
                            same = cand
                    val, nxt = same if same[0] >= change[0] else change
                    key = left, (i if left else j % n), (j % n if left else i)
                    trace[key] = nxt
                    if val + 1 > row[left][0]:
                        row[left] = val + 1, key
                    if n - (j - i) >= 3 and val + 1 > best:
                        best, root = val + 1, key
            table[t, span] = row
    result = []
    while root is not None:
        result.append(root)
        root = trace[root]
    assert len(result) == best
    return result


def turns(word):
    chosen = max((plan(word, p) for p in (0, 1)), key=len)
    walk = draw(word, chosen)
    assert score(word, walk) >= 2 * len(chosen)
    return walk
