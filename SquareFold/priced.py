"""Match one X to a two-step pair or to a single Y, then optimize the drawing."""

from itertools import groupby

from capacity import double
from pivot import step
from strip import cap, link, path, score, zig


def units(h, p):
    u = []
    for i in h:
        if i % 2 == p:
            u.append(("X", (i,)))
        elif u and u[-1] == ("L", (i - 2,)):
            u[-1] = ("S", (i - 2, i))
        else:
            u.append(("L", (i,)))
    return u


def maximum(w):
    """Half-contact units. Return an optimal cut and nested list."""
    n = len(w)
    if n == 0:
        return 0, []
    q = [0 if c == "X" else 3 + (c == "S") for c in w]
    v = [[0] * (n + 1) for _ in range(n)]
    for k in range(2, n + 1):
        for i in range(n):
            j = (i + k - 1) % n
            t = v[(i + 1) % n]
            pay = q[i] + q[j] if bool(q[i]) != bool(q[j]) else 0
            v[i][k] = max(t[k - 1], v[i][k - 1], pay + t[k - 2])
    i = max(range(n), key=lambda a: v[a][n])
    k, pairs, value = n, [], v[i][n]
    while k > 1 and v[i][k]:
        j = (i + k - 1) % n
        t = v[(i + 1) % n]
        if bool(q[i]) != bool(q[j]) and v[i][k] == q[i] + q[j] + t[k - 2]:
            pairs.append((i, j))
            i, k = (i + 1) % n, k - 2
        elif t[k - 1] == v[i][k]:
            i, k = (i + 1) % n, k - 1
        else:
            k -= 1
    return value, pairs


def blocks(u, pairs):
    out = []
    for left, section in groupby(pairs, key=lambda ij: u[ij[0]][0] == "X"):
        xs, ys = [], []
        for i, j in section:
            x, y = (i, j) if left else (j, i)
            xs.append(u[x][1][0])
            ys.extend(reversed(u[y][1]) if left else u[y][1])
        out.append((1 if left else -1, xs, ys))
    return out


def bound(plan, n):
    value, odds, cuts = 0, 0, 0
    prev_pair = False
    for s, xs, ys in plan:
        singles = 2 * len(xs) - len(ys)
        value += 2 * len(xs) - (singles + 1) // 2
        odds += singles % 2
        # The lone Y is placed first within each odd short cluster.
        a, lengths = 0, []
        for j in range(1, len(ys) + 1):
            if j == len(ys) or (ys[j - 1] - ys[j]) * s != 2:
                lengths.append(j - a)
                a = j
        assert sum(t % 2 for t in lengths) == singles
        if prev_pair and lengths[0] % 2 and (s * (prev_x - ys[0])) % n == 3:
            cuts += 1
        prev_x = xs[-1]
        prev_pair = lengths[-1] >= 2
    return value - cuts, odds, cuts


def choices(state, d, e, r):
    # N: no rays. Y: right ray. C: both rays. V: X below its partner.
    if state == "O":
        yield ("C" if not r else "Y" if r == 2 else "N"), "open", 1 + bool(r)
        return
    switch = d % 2
    if not r:
        if state != "V":
            yield ("C" if switch or e >= 4 or state == "C" else "Y"), "one", 1
            if state == "C" and not switch:
                yield ("Y" if e == 2 else "N"), "slide", 2
            if state == "C" and switch:
                yield "N", "square", 3
        elif switch and e >= 5:
            yield "C", "one", 1
        elif not switch:
            yield ("C" if e == 2 else "N"), "one", 1
        return
    if state == "V":
        if switch:
            yield ("Y" if r == 2 else "N"), "two", 2
        elif e == 2 or r == 2 or d >= 6:
            yield "V", "two", 2
    else:
        if not switch and (state in ("Y", "C") or e == 2):
            yield ("Y" if r == 2 else "N"), "right", 2
        if switch or e >= 4:
            yield "V", "two", 2


def optimize(plan, n, *, triples=False, rules=None, leftover=1, two_center=None, four=False):
    # Process one X at a time and remember how many Y's of the block are used.
    ends = {("O", None): (0, None)}
    for s, xs, ys in plan:
        row = {(0, f, end): item for (f, end), item in ends.items()}
        for t, x in enumerate(xs):
            local = None if rules is None else rules(s, xs, t)
            new = {}
            for (j, state, last_y), (v, trace) in row.items():
                bound_per_x = 4 if four else 3 if triples else 2
                for count in range(1,bound_per_x+1):
                    k = j + count
                    if not len(xs) - t - 1 <= len(ys) - k <= bound_per_x * (len(xs) - t - 1) + leftover:
                        continue
                    # S71 can skip a complete pair before the first used Y.
                    for a in range(j, k if four else min(j+2, k)):
                        y, z = ys[a], ys[k - 1]
                        r = s * (y - z) % n
                        if state == "O":
                            d, e = 0, s * (x - y) % n
                        else:
                            i, b = (xs[t - 1], ys[j - 1]) if t else (last_y, last_x)
                            d, e = s * (x - i) % n, s * (b - y) % n
                        available = (choices(state, d, e, r) if local is None
                                     else local(state, d, e, r, ys[j-1] if t else None))
                        for out, kind, gain in available:
                            if (k, out, z) in new and new[k, out, z][0] >= v + gain:
                                continue
                            entry = (s, x, y, z, d, e, r, kind, out)
                            new[k, out, z] = v + gain, (entry, trace)
            if t == 1 and two_center is not None:
                # Skip the first two ordinary advances in one step.
                for (f, end), (v, trace) in ends.items():
                    if f != 3:
                        continue
                    option = two_center(s, xs, ys, last_x, end)
                    if option is not None:
                        entry, gain = option
                        key = 2, 3, ys[1]
                        if key not in new or new[key][0] < v + gain:
                            new[key] = v + gain, (entry, trace)
            row = new
        ends = {(f, z): value for (j, f, z), value in row.items()}
        last_x = xs[-1]
    value, trace = max(ends.values(), key=lambda item: item[0])
    moves = []
    while trace is not None:
        m, trace = trace
        moves.append(m)
    return value, moves[::-1]


def draw(word, moves, join=False):
    if not moves and join:
        return [(0, 0)] + cap(len(word) - 1), []
    if not moves:
        return [(i, 0) for i in range(len(word))], []
    n = len(word) if join else len(word) + 4 + len(word) % 2
    sites = [None] * n
    claims = []

    def put(i, v):
        assert sites[i] is None
        sites[i] = v

    state = "O"
    for s, x, y, z, d, e, r, kind, out in moves:
        if kind == "open":
            if not r:
                bottom = [(0, 0)] + [(a, -b) for a, b in cap(e)]
            else:
                a, b = e // 2, r // 2
                bottom = [(0, 0)] + path((0, 0), (-a, 0), (-a, -1),
                                         (b, -1), (b, 0), (1, 0))
            for k, (a, b) in enumerate(bottom):
                put((x - s * k) % n, (s * a, b))
        else:
            i, j = (last_y, last_x) if d % 2 else (last_x, last_y)
            u, v = sites[last_x if state == "V" else i]
            if kind == "slide":
                m = zig(d, e)
                px, py = m.left, m.right
                claims.append((x, j))
            elif kind == "square":
                a, b = d // 2, e // 2
                px = path((0, 0), (-a, 0), (-a, 1), (0, 1))
                py = path((1, 0), (1 + b, 0), (1 + b, 1), (1, 1))
                claims.extend([(x, i), (j, y)])
            elif kind == "right":
                m = double(d, e, r, 2)
                px, py = m.left, m.right
            else:
                px, py, f, bonus = step("V" if state == "V" else "H", d, e, r)
                assert f == ("V" if out == "V" else "H") and bonus == bool(r)
                if kind == "one" and out == "C" and state == "C" and e == 2:
                    # Keep both rays by taking the long loop on the old row.
                    m = link(d, e, 3)
                    px, py = m.left, m.right
            assert len(px) == d and len(py) == e + r
            for start, inc, arm in ((i, s, px), (j, -s, py)):
                for k, (a, b) in enumerate(arm, 1):
                    put((start + inc * k) % n, (u + s * a, v + b))
        claims.append((x, y))
        if r:
            claims.append((x, z))
        state, last_x, last_y = out, x, z
    u, v = sites[x]
    for k, (a, b) in enumerate(cap(s * (z - x) % n)[:-1], 1):
        pos = (u - s * b, v + a) if state == "V" else (u + s * a, v + b)
        put((x + s * k) % n, pos)
    assert None not in sites
    return sites[:len(word)], claims


def both(plan):
    return plan, [(-s, xs[::-1], ys[::-1]) for s, xs, ys in reversed(plan)]


def fold(word, h, p, join=False):
    if join:
        # Either endpoint may be omitted from the selected sites.
        n = len(word)
        assert n >= 4 and n % 2 == 0 and word[0] == word[-1] == "H"
        assert 0 not in h or n-1 not in h
        assert not h or n + h[0] - h[-1] >= 3
    u = units(h, p)
    total, pairs = maximum("".join(c for c, _ in u))
    plan = blocks(u, pairs)
    n = len(word) if join else len(word) + 4 + len(word) % 2
    options = []
    for direction in both(plan):
        low, odds, cuts = bound(direction, n)
        assert 2 * low == total - odds - 2 * cuts
        value, moves = optimize(direction, n)
        assert value >= low
        options.append((value, moves))
    value, moves = max(options, key=lambda z: z[0])
    assert value >= total // 2
    walk, claims = draw(word, moves, join)
    assert len(claims) == value and score(word, walk) >= value + join
    if not join and total%2 and 2*score(word,walk)<total:
        from round_up import raise_score
        raised = raise_score(word,u,total,plan)
        if raised is not None:
            return raised
    return walk


def retain(h, p):
    """Keep all Y, then as many X as possible without adjacency or X gaps two."""
    sites = set(h)
    last_x = -4
    selected = []
    for i in h:
        if i % 2 == p:
            if i-1 in sites or i+1 in sites or i-last_x < 4:
                continue
            last_x = i
        selected.append(i)
    return selected


def candidate(word):
    h = [i for i, a in enumerate(word) if a == "H"]
    walks = []
    for p in (0, 1):
        chosen = retain(h, p)
        walks.append(fold(word, chosen, p))
        if chosen == h and len(word) >= 4 and len(word) % 2 == 0 and word[0] == word[-1] == "H":
            for selected in (h[1:], h[:-1]):
                walks.append(fold(word, selected, p, join=True))
    return max(walks, key=lambda w: score(word, w))
