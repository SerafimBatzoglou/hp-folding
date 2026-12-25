
"""Stack rows accepting a positive prefix or suffix. See ARCHES.md."""
from functools import cache
from pathlib import Path

from flank import layer as plain
from fold import diff, score, split
from pivot import turn
from relay import join, place
from terraces import BAR, near, touch
from two_ends import expand, invert


def read():
    yield 3, 3, 0, (), ()
    for line in Path(__file__).with_name('arches_rows.txt').read_text().splitlines():
        w, k, m, *data = map(int, line.split())
        if len(data) != 2*k+6*m:
            raise ValueError('Wrong row length')
        points = list(zip(data[::2], data[1::2]))
        lanes = []
        for i in range(m):
            j = k+3*i
            a, b, u = points[j:j+3]
            one = a if near(a, points[i+1]) else b
            lanes.append((one, a, b, u))
        yield w, k, m, points[:k], lanes+[None]*(k-m-1)


ROWS = tuple(read())
WIDTH, SIZE, COUNT, _, _ = zip(*ROWS)
# Positive index for a prefix, negative for the reversed suffix. All-zero
# interiors use the original set of sites in both phases.
MOVES = [j for i in range(1, len(ROWS)) for j in ((i, -i) if COUNT[i] else (i,))]


def layer(j, phase, z):
    if not j:
        return plain(0, phase, z)
    w, k, m, points, lanes = ROWS[abs(j)]
    flip = phase ^ (j < 0) if m else 0

    def f(p):
        return place(p, w, flip, z)

    pts = [f(p) for p in points]
    specs = [None if s is None else
             (f(s[0]), f(s[1]), f(s[2]), diff(f(s[3]), f((0, 0)))) for s in lanes]
    return invert(pts, specs) if phase != flip else (pts, specs)


@cache
def extra(j, p):
    q = frozenset(layer(j, p, 0)[0])-frozenset(BAR)
    return q, 11-SIZE[abs(j)]+touch(q, q, 0)//2+sum(touch(q, BAR, d) for d in (-1, 0, 1))


@cache
def credit(p, i, j):
    if p and WIDTH[abs(i)] < WIDTH[abs(j)]:
        return None
    a = extra(i, 1-p)[0]
    q, base = extra(j, p)
    return base+sum(((x, y, 0) in a)+((x+1, y, 0) in a)+((x, y+1, 0) in a)
                    for x, y, _ in q)


@cache
def masks():
    table = {}
    for j in MOVES:
        k, m = SIZE[abs(j)], COUNT[abs(j)]
        x = ((1 << m)-1) << (k-1-m if j < 0 else 0)
        table.setdefault(k, {}).setdefault(x, []).append(j)
    return table


def plan(gs):
    """Maximum excess on a prefix, charging 25 per leading dummy."""
    h = len(gs)+1
    flags = [0, 0]+[int(bool(g)) for g in gs]+[0]
    span = max(SIZE)+1
    dp = [[{}, {}] for _ in range(span)]
    best, stop, trace = 0, 0, 0
    table = masks()
    bits = sum(x << i for i, x in enumerate(flags[:span]))
    for t in range(-2, h+1):
        state = dp[t % span]
        if t <= 0:
            state[0][0] = (25*t, -t)
        options = [0] if t+3 <= h else []
        for k, group in table.items():
            if t+k <= h:
                options.extend(group.get(bits & ((1 << (k-1))-1), ()))
        for p, scores in enumerate(state):
            if not scores:
                continue
            for val, link in scores.values():
                if val > best:
                    best, stop, trace = val, t, link
            for j in options:
                k = SIZE[abs(j)]
                nxt = dp[(t+k) % span][1-p]
                top = None
                for i, (val, link) in scores.items():
                    b = credit(p, i, j)
                    if b is None:
                        continue
                    v = val+3*b-8*k
                    if top is None or v > top:
                        top, prev = v, link
                if top is not None:
                    nxt[j] = top, (j, prev)
            scores.clear()
        bits >>= 1
        if t+span < h:
            bits |= flags[t+span+2] << (span-1)
    rows = []
    while isinstance(trace, tuple):
        j, trace = trace
        rows.append(j)
    rows.reverse()
    while stop < h or len(rows) % 4 != 3:
        rows.append(0)
        stop += 3
    return rows, trace, best


def side(rows, descending):
    pts, lanes = [], []
    for z, j in enumerate(rows):
        a, b = layer(j, z % 2, z)
        if z:
            lanes.append(join(pts[-1], a[0], (2*(z % 2)-1, 0, 0)))
        pts.extend(a)
        lanes.extend(b)
    if descending:
        c = (2, 1, len(rows)-1)
        pts = [diff(c, x) for x in pts]
        lanes = [None if s is None else
                 tuple(diff(c, x) for x in s[:3])+(diff((0, 0, 0), s[3]),) for s in lanes]
    return pts, lanes


def build(rows):
    m = len(rows)//2
    low, a = side(rows[:m], False)
    high, b = side(rows[m+1:], True)
    center, c = turn(low[-1], high[0], SIZE[abs(rows[m])], m)
    return low+center+high, a+c+b


def arches(word):
    lead, gs, tail = split(word)
    h = len(gs)+1
    if h <= 168:
        raise ValueError('Use the earlier algorithm below 169 H')
    rows, start, _ = plan(gs)
    pts, lanes = build(rows)
    pts = pts[start:start+h]
    return ([(pts[0][0], pts[0][1], -d) for d in range(lead, 0, -1)]
            + expand(pts, lanes[start:start+h-1], gs)
            + [(pts[-1][0], pts[-1][1], pts[-1][2]-d) for d in range(1, tail+1)])


def sufficient(word):
    """A sufficient 3/4 test on any input with at least 169 H's."""
    _, gs, _ = split(word)
    if len(gs) < 168:
        return False
    g = sum(bool(x) for x in gs)
    r = sum(x > 0 and not y for x, y in zip(gs, gs[1:]+[0]))
    l = sum(x > 1 for x in gs)
    return 16*plan(gs)[2]+66*g+27*(r+l)-52*(len(gs)+1) >= 5661


def solve(word):
    from canopy import solve as previous
    best = previous(word)
    if word.count('H') <= 168:
        return best
    return max((best, arches(word)), key=lambda w: score(word, w))


if __name__ == '__main__':
    import sys
    s = sys.argv[1]
    walk = arches(s)
    print(score(s, walk), walk)
