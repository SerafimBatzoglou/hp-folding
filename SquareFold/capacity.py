"""Nested opposite-color matching with a capacity of two on one side."""

from strip import path, link, switch, rise, mirror, Move, reflect, cap, score


def match(h, p):
    # Give color p two consecutive copies. All other sites have one.
    sites = [i for i in h for _ in range(1 + (i % 2 == p))]
    return match_tokens(sites)


def match_tokens(sites):
    """A circular sequence of physical indices, allowing repeated tokens."""
    n = len(sites)
    if n == 0:
        return []
    seq = sites * 2
    table = [[0] * (n + 1) for _ in range(n)]
    for width in range(2, n + 1):
        for i in range(n):
            a = table[(i + 1) % n]
            table[i][width] = max(
                a[width - 1],
                table[i][width - 1],
                a[width - 2] + int((seq[i] ^ seq[i + width - 1]) & 1),
            )
    i = max(range(n), key=lambda t: table[t][n])
    width = n
    pairs = []
    while width >= 2 and table[i][width]:
        j = i + width - 1
        row = table[(i + 1) % n]
        if (seq[i] - seq[j]) % 2 and 1 + row[width - 2] == table[i][width]:
            pairs.append((seq[i], seq[j]))
            i = (i + 1) % n
            width -= 2
        elif row[width - 1] == table[i][width]:
            i = (i + 1) % n
            width -= 1
        else:
            width -= 1
    return pairs


def groups(pairs, p):
    out = []
    for i, j in pairs:
        left = i % 2 == p
        x, y = (i, j) if left else (j, i)
        if out and x == out[-1][1]:
            assert left == out[-1][0] and len(out[-1][2]) == 1
            out[-1][2].append(y)
        else:
            out.append((left, x, [y]))
    assert len({x for left, x, ys in out}) == len(out)
    return out


def allocate(h, p, pairs, n):
    # Repack Y sites consecutively in each run of constant orientation.
    g = groups(pairs, p)
    yy = [i for i in h if i % 2 != p]
    at = {y: i for i, y in enumerate(yy)}
    out = []
    yfree = True
    for k, (left, x, ys) in enumerate(g):
        change = k and left != g[k - 1][0]
        direction = 1 if left else -1
        if not k or change:
            pos = at[ys[0]]
        a = yy[pos]
        take = len(ys)
        if k:
            _, u, v = out[-1]
            prevX, prevY = (v[-1], u) if change else (u, v[-1])
            d = direction * (x - prevX) % n
            e = direction * (prevY - a) % n
            assert d % 2 == e % 2 == int(bool(change))
            if d <= 3 or (not change and d == 4 and e > 2 and not yfree):
                take = 1
            yfree = bool(change or d >= 4 or e == 2 or yfree)
        pos = (pos - direction) % len(yy)
        used = [a]
        if take == 2:
            b = yy[pos]
            used.append(b)
            yfree = direction * (a - b) % n == 2
            pos = (pos - direction) % len(yy)
        out.append((left, x, used))
    return out


def double(d, e, r, f):
    # X on the left. The final Y gap r is even.
    if d % 2:
        assert d >= 5 and e >= 3
        a = link(d - 1, 4, 0).left
        b = switch(3, e).right
        height = 4
    elif d >= 6 and e >= 4 and not f & 2:
        a = link(d - 2, 4, 0).left + [(0, 5)]
        b = link(4, e, 0).right
        height = 5
    else:
        assert d >= 4 and (e == 2 or f & 2)
        a = switch(d - 1, 3).left
        b = mirror(rise(e, True)[0])
        height = 3
    u = 1 + r // 2
    return Move(
        a + [(1, height)],
        b + path((1, height - 1), (u, height - 1), (u, height), (2, height)),
        2 * int(r == 2),
        "M",
    )


def draw(word, assigned):
    n = len(word) + 4 + len(word) % 2
    if not assigned:
        return [(i, 0) for i in range(len(word))]
    sites = [None] * n
    left, x, y = assigned[0]
    i, j = (x, y[-1]) if left else (y[-1], x)
    if len(y) == 1:
        lower = [(0, 0)] + [(a, -b) for a, b in cap((i - j) % n)]
        f = 3
    else:
        sign = 1 if left else -1
        t = (sign * (x - y[0]) % n - 1) // 2
        r = sign * (y[0] - y[1]) % n
        lower = [(0, 0)] + path(
            (0, 0), (-t, 0), (-t, -1), (0, -1), (r // 2, -1), (r // 2, 0), (1, 0)
        )
        if not left:
            lower = mirror(lower[::-1])
        f = (2 if left else 1) * int(r == 2)
    assert len(lower) == (i - j) % n + 1
    for t, pos in enumerate(lower):
        sites[(i - t) % n] = pos
    for left, x, ys in assigned[1:]:
        k, l = (x, ys[0]) if left else (ys[0], x)
        d, e = (k - i) % n, (j - l) % n
        if len(ys) == 1:
            op = switch(d, e) if d % 2 else link(d, e, f)
        elif left:
            op = double(d, e, (ys[0] - ys[1]) % n, f)
        else:
            op = reflect(double(e, d, (ys[1] - ys[0]) % n, 2 * (f & 1) + (f >> 1)))
        X, Y = sites[i]
        for u, v in op.left:
            i = (i + 1) % n
            sites[i] = (X + u, Y + v)
        for u, v in op.right:
            j = (j - 1) % n
            sites[j] = (X + u, Y + v)
        assert (i, j) == ((x, ys[-1]) if left else (ys[-1], x))
        f = op.free
    X, Y = sites[i]
    for t, (u, v) in enumerate(cap((j - i) % n), 1):
        sites[(i + t) % n] = (X + u, Y + v)
    return sites[: len(word)]


def costs(h, p):
    # A failed double has a short X gap, a close switch, or an isolated Y.
    hs = set(h)
    short = sum(i + 2 in hs for i in h if i % 2 == p)
    close = sum(i + 3 in hs for i in h)
    fours = sum(i + 4 in hs for i in h if i % 2 == p)
    isolated = sum(i - 2 not in hs and i + 2 not in hs for i in h if i % 2 != p)
    return short + close + min(fours, isolated)


def fold(word, h, p):
    pairs = match(h, p)
    plan = allocate(h, p, pairs, len(word) + 4 + len(word) % 2)
    pay = sum(len(ys) for _, _, ys in plan)
    assert pay >= len(pairs) - costs(h, p)
    walk = draw(word, plan)
    assert score(word, walk) >= pay
    return walk


def capacity(word):
    orig = [i for i, c in enumerate(word) if c == "H"]
    # A projection is used only to remove any actual covalent HH edge.
    h = [i for i in orig if i == 0 or word[i - 1] != "H"]
    return max((fold(word, h, p) for p in (0, 1)), key=lambda w: score(word, w))
