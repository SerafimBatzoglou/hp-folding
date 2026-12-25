"""Three directional layouts with a deeper return path, see DEEP.md."""

from functools import cache
import strip

SPECIAL = {(0, 2): (0, 1), (0, 1, 2): (1, 3), (0, 0, 0, 2): (1, 4)}


@cache
def moves(state, w):
    out = list(strip.moves(state, w))
    for side in (0, 1):
        pattern = w[::-1] if side else w
        if pattern not in SPECIAL:
            continue
        r, v = SPECIAL[pattern]
        l, g, h = -1, 1, 0
        if side:
            l, r, g, h = -r, 1, h, g
        x, f = state[side]
        if x <= l:
            target = ((r, h), strip.decay(state[1 - side]))
            out.append(
                (
                    target[::-1] if side else target,
                    v + int(f and g and x == l),
                    side,
                    None,
                )
            )
    return tuple(out)


def ladder(t, n):
    k = n // 2
    return [(t, -d) for d in range(2, 2 + k)] + [
        (t + 1, -d) for d in range(n - k, 0, -1)
    ]


def interior(gaps, side, l):
    if l is not None:
        return strip.interior(gaps, side, l)
    if side:
        return [(1 - x, -y) for x, y in reversed(interior(gaps[::-1], 0, None))]
    p = [(-1, -1)]
    if len(gaps) == 2:
        return p + ladder(-1, gaps[-1])
    if len(gaps) == 3:
        p.extend([(-1, -2), (0, -1)])
    else:
        p.extend([(0, -1), (-1, -2)])
    return p + ladder(0, gaps[-1])


def column(w):
    return strip.column(w, moves, interior)
