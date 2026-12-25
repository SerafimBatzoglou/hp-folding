"""Single-column folding with groups of up to four gaps. See STRIP.md."""

from functools import cache
from rows import ends, outward, score
from promote import lower, solve as earlier

INITIAL = ((0, 0), (0, 0))
TYPES = "0SL"


@cache
def layouts(w):
    """Return (left, right, first H, last H, number of promoted H's)."""
    if len(w) == 1:
        return ((None,), ((0, 0, 0, 0, 0),), ((-1, 0, 0, 0, 0), (0, 1, 0, 0, 0)))[w[0]]
    a, b = w[0], w[-1]
    if len(w) == 2 and min(a, b) < 2:
        return ((-int(a > 0), int(b > 0), int(a == 0), int(b == 0), 1),)
    if len(w) == 3:
        if a == b == 0:
            return ((-1, 0, 1, 1, 2), (0, 1, 1, 1, 2))
        if min(a, b) == 0 and (w[1] == 0 or w[1] == max(a, b) == 1):
            return ((-1, 1, int(a == 0), int(b == 0), 2),)
    if len(w) == 4 and a == b == 0 and max(w[1:3]) < 2:
        return ((-1, 1, 1, 1, 3),)
    return ()


def decay(v):
    x, h = v
    return (x - 1, h) if x > -1 else (-1, 0)


@cache
def moves(state, w):
    """Return successor, gain over the gap count, side and relative ray."""
    out = []
    for tab in layouts(w):
        if tab is None:
            out.append((tuple(map(decay, state)), 0, 0, 0))
            continue
        l, r, g, h, k = tab
        for side in (0, 1):
            x, f = state[side]
            if x > l:
                continue
            target = ((r, h), decay(state[1 - side]))
            pay = max(0, 2 * k - 1) + int(x == l and f and g)
            out.append((target[::-1] if side else target, pay, side, l))
    return tuple(out)


def pending(s):
    return int((1, 1) in s)


def plan(gaps, options=moves):
    types = tuple(min(n, 2) for n in gaps)
    tables = [{INITIAL: (0, None)}]
    for i in range(1, len(types) + 1):
        table = {}
        for j in range(max(0, i - 4), i):
            w = types[j:i]
            for s, (v, link) in tables[j].items():
                for t, r, side, l in options(s, w):
                    if t not in table or table[t][0] < v + r:
                        table[t] = v + r, (j, i, side, l, link)
        tables.append(table)
    pay, link = max(
        ((v - pending(s), link) for s, (v, link) in tables[-1].items()),
        key=lambda z: z[0],
    )
    path = []
    while link is not None:
        j, i, side, l, link = link
        path.append((j, i, side, l))
    return pay, path[::-1]


def group(gaps, l):
    """Lower-side interiors joining (0,0) to (1,0), first reserved ray l."""
    a, b = gaps[0], gaps[-1]
    if len(gaps) == 1:
        return outward(l, a)
    if len(gaps) == 2:
        # lower() also permits zero legs via dropping the tip's P neighbor.
        p = lower(max(1, a), max(1, b))
        return p[int(a == 0) : len(p) - int(b == 0)]
    first = l + int(a > 0)
    p = []
    if a:
        p.extend(lower(a, 1)[:a])
    p.append((first, -1))
    for i, n in enumerate(gaps[1:-1], first):
        p.extend((x, y - 1) for x, y in outward(i, n))
        p.append((i + 1, -1))
    if b:
        p.extend(lower(1, b)[-b:])
    return p


def interior(gaps, side, l):
    if not side:
        return group(gaps, l)
    if len(gaps) == 1:
        return outward(l + 1 if gaps[0] > 1 else 0, gaps[0], False)
    left = (
        -1
        if len(gaps) == 4 or (len(gaps) == 3 and (gaps[0] or gaps[-1]))
        else (-int(gaps[-1] > 0) if len(gaps) == 2 else -1 - l)
    )
    return [(1 - x, -y) for x, y in reversed(group(gaps[::-1], left))]


def column(w, options=moves, route=interior):
    head, gaps, tail = ends(w)
    if not gaps:
        return [(i, 0) for i in range(len(w))]
    path = [(i, 0) for i in range(-head, 1)]
    choices = plan(gaps, options)[1]
    for u, (a, b, s, l) in enumerate(choices):
        path.extend((u + x, y) for x, y in route(gaps[a:b], s, l))
        path.append((u + 1, 0))
    path.extend((len(choices) + i, 0) for i in range(1, tail + 1))
    return path


def solve(w):
    return max(
        (column(w), column(w[::-1])[::-1], earlier(w)), key=lambda p: score(w, p)
    )
