"""Pair the parity runs by reflection. Use surplus H's for extra contacts."""

from strip import path, mirror, switch, link, rise, cap, score


def runs(h):
    if not h or all((i - h[0]) % 2 == 0 for i in h):
        return []
    t = next(k for k, i in enumerate(h) if (i - h[k - 1]) % 2)
    blocks = []
    for i in h[t:] + h[:t]:
        if not blocks or (i - blocks[-1][-1]) % 2:
            blocks.append([])
        blocks[-1].append(i)
    return blocks


def plans(blocks):
    r = len(blocks) // 2
    for s in range(r):
        # At the cut just before run s, pair runs s+k and s-1-k.
        pairs = [(blocks[s + k], blocks[(s - 1 - k) % (2 * r)][::-1]) for k in range(r)]
        b = sum(len(a) != len(c) for a, c in pairs)
        v = sum(min(len(a), len(c)) for a, c in pairs)
        yield v + (b // 2 + 1 if b else 0), pairs


def draw(n, pairs):
    N = n + 4 + n % 2
    out = [None] * N

    def place(i, point):
        assert out[i] is None
        out[i] = point

    def half(groups, take):
        # Both new arms start at the lower cap. The first index advances.
        prev = None
        f = 3
        height = 0
        for k, (a, b) in enumerate(groups):
            skip_a = int(k in take and len(a) > len(b))
            skip_b = int(k in take and len(b) > len(a))
            for t, (i, j) in enumerate(zip(a[skip_a:], b[skip_b:])):
                if prev is None:
                    if k in take:
                        # Traversal from the short side around the cap.
                        x, y, z = (j, a[0], i) if skip_a else (i, b[0], j)
                        sign = -1 if skip_a else 1
                        u = (sign * (x - y) % N - 1) // 2
                        v = (sign * (y - z) % N) // 2
                        start = [(0, 0)] + path(
                            (0, 0), (-u, 0), (-u, -1), (v, -1), (v, 0), (1, 0)
                        )
                        if skip_a:
                            start = mirror(start[::-1])
                        f = (1 if skip_a else 2) * int(v == 1)
                    else:
                        start = [(0, 0)] + [(x, -y) for x, y in cap((i - j) % N)]
                    assert len(start) == (i - j) % N + 1
                    for p, pt in enumerate(start):
                        place((i - p) % N, pt)
                else:
                    l, h = prev
                    d, e = (i - l) % N, (h - j) % N
                    if t:
                        op = link(d, e, f)
                        left, right, f = op.left, op.right, op.free
                    else:
                        op = switch(d, e)
                        left, right = op.left, op.right
                        if k in take:
                            assert f == 3

                            def hook(g, w):
                                u = (g - 1) // 2
                                pts = path((0, 0), (-u, 0), (-u, 1), (0, 1))
                                arm, clear = rise(w, False)
                                return pts + [(x, y + 1) for x, y in arm], clear

                            if skip_a:
                                left, free = hook((a[0] - l) % N, (i - a[0]) % N)
                                f = 2 + free
                            else:
                                aux, free = hook((h - b[0]) % N, (b[0] - j) % N)
                                right = mirror(aux)
                                f = 1 + 2 * free
                        else:
                            f = 3
                    assert len(left) == d and len(right) == e
                    assert left[-1][1] == right[-1][1]
                    for p, (x, y) in enumerate(left, 1):
                        place((l + p) % N, (x, y + height))
                    for p, (x, y) in enumerate(right, 1):
                        place((h - p) % N, (x, y + height))
                    height += left[-1][1]
                prev = i, j
        return i, j, height

    ids = [k for k, (a, b) in enumerate(pairs) if len(a) != len(b)]
    cut = ids[-1] if ids and len(ids) % 2 == 0 else len(pairs)
    i, j, h = half(pairs[:cut], set(ids[::2]))
    if cut == len(pairs):
        for t, (x, y) in enumerate(cap((j - i) % N)[:-1], 1):
            place((i + t) % N, (x, h + y))
    else:
        tail = [(b[::-1], a[::-1]) for a, b in reversed(pairs[cut:])]
        bottom = out
        out = [None] * N
        u, v, w = half(tail, {len(tail) - 1})
        upper = out
        out = bottom
        for k, pt in enumerate(upper):
            if pt is not None:
                x, y = pt
                place(k, (1 - x, h + 3 + w - y))
        op = switch((v - i) % N, (j - u) % N)
        for t, (x, y) in enumerate(op.left[:-1], 1):
            place((i + t) % N, (x, h + y))
        for t, (x, y) in enumerate(op.right[:-1], 1):
            place((j - t) % N, (x, h + y))
    assert None not in out
    return out[:n]


def reflect_runs(word):
    h = [i for i, c in enumerate(word) if c == "H" and (i == 0 or word[i - 1] != "H")]
    blocks = runs(h)
    if not blocks:
        return [(i, 0) for i in range(len(word))]
    v, pairs = max(plans(blocks), key=lambda p: p[0])
    walk = draw(len(word), pairs)
    assert score(word, walk) >= v
    return walk
