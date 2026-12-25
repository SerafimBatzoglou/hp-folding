"""Two possible endings for nested X against two-step Y pairs, even at short joins."""

from bridge import bound, select
from hook_pairs import V, draw, options
from priced import blocks, maximum
from strip import score


def endings(plan, n):
    """Trace one vertical and one horizontal drawing of the given inward plan."""
    ver = hor = ("O", None, None)
    old_x = old_s = pending = None
    for s, xs, ys in plan:
        assert len(ys) == 2 * len(xs)
        for x, y, z in zip(xs, ys[::2], ys[1::2]):
            assert s * (y - z) % n == 2

            def extend(prev, a, b, kind):
                f, end, trace = prev
                if old_s is None:
                    d, e = 0, s * (x - a) % n
                elif s != old_s:
                    d, e = s * (x - end) % n, s * (old_x - a) % n
                else:
                    d, e = s * (x - old_x) % n, s * (end - a) % n
                r = s * (a - b) % n
                out, = (g for g, move, pay in options(f, d, e, r)
                        if move == kind and pay == 2)
                return out, b, ((s, x, a, b, d, e, r, kind, out), trace)

            if old_s is None:
                ver, hor = extend(ver, y, z, "vertical opening"), extend(hor, y, z, "opening")
            elif old_s != s:
                ver, hor = extend(hor, y, z, "change"), extend(ver, y, z, "pivot")
            else:
                d = s * (x - old_x) % n
                if d == 2:
                    assert pending is None and hor[0] == 2
                    ver, hor = extend(hor, y, z, "turn"), extend(hor, y, y, "right")
                else:
                    ver = extend(ver, y, z, "pivot")
                    if d == 4 and pending is not None:
                        hor = extend(hor, pending, y, "double")
                    else:
                        hor = extend(hor, y, z, "double")
            pending = None if hor[1] == z else z
            assert ver[:2] == (V, z)
            assert hor[0] in (0, 2) and (hor[0] == 2 or pending is not None)
            old_x, old_s = x, s
    for _, _, trace in (ver, hor):
        moves = []
        while trace is not None:
            move, trace = trace
            moves.append(move)
        yield moves[::-1]


def improve(word, current):
    """Maximize the count certificate, drawing a witness only if needed."""
    for p in (0, 1):
        u = select(word, p, free_joins=True)
        x = sum(t == "X" for t, _ in u)
        f = bound(x, len(u) - x)
        if 2 * f <= score(word, current):
            continue
        value, pairs = maximum("".join(t for t, _ in u))
        assert value == 4 * len(pairs) >= 4 * f
        plan = blocks(u, pairs)
        n = len(word) + 4 + len(word) % 2
        for moves in endings(plan, n):
            walk, claims = draw(word, moves)
            assert score(word, walk) >= len(claims) == 2 * len(pairs)
            if score(word, walk) > score(word, current):
                current = walk
    return current
