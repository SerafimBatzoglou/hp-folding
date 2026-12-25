"""A short gap can be at either end of its parity run independently."""

from detour import hook
from sparse import plans, realize, ceiling
from strip import Move, link, reflect, switch, zig, score, path, mirror
from star import star


def applicable(word):
    if "HH" in word:
        return False
    h = [i for i, c in enumerate(word) if c == "H"]
    return all(
        (j - i != 2 or (h[k - 1] - i) % 2 or (h[(k + 2) % len(h)] - i) % 2)
        for k, (i, j) in enumerate(zip(h, h[1:]))
    )


def bridge(left, right):
    # Left has an interior H in the earlier gap, right in the later.
    d, e, u, _ = left
    f, g, _, v = right
    assert u and v and (e == 2 or f == 2)
    a = switch(u, e + v)
    b = switch(d - u + f, g - v)
    if e == 2:
        # B1 is two steps up, then a U ends one row higher.
        t = (v - 1) // 2
        a = Move(a.left, mirror(path((0, 0), (0, 2), (-t, 2), (-t, 3), (0, 3))), 1, "U")
    if f == 2:
        t = (d - u - 1) // 2
        b = Move(path((0, 0), (-t, 0), (-t, 1), (0, 1), (0, 3)), b.right, 3, "V")
    return a, b


def route(gaps):
    start = 0
    while start < len(gaps):
        stop = start
        while stop + 1 < len(gaps):
            d, e, u, v = gaps[stop]
            f, g, w, x = gaps[stop + 1]
            if u and x and (e == 2 or f == 2):
                yield from plain(gaps[start:stop])
                yield from bridge(gaps[stop], gaps[stop + 1])
                break
            if v and w and (d == 2 or g == 2):
                yield from plain(gaps[start:stop])
                yield from map(reflect, bridge((e, d, v, u), (g, f, x, w)))
                break
            stop += 1
        else:
            yield from plain(gaps[start:])
            return
        start = stop + 2


def plain(gaps):
    free = 3
    last = 2
    for d, e, u, v in gaps:
        if min(d, e) >= 4 and u and free & 1:
            op = hook(d, e, u)
        elif min(d, e) >= 4 and v and free & 2:
            op = reflect(hook(e, d, v))
        elif d == 2 and free & 1 and free & 2:
            op = reflect(zig(e, d))
        elif free & 2 and (d == 2 or free & 1):
            op = zig(d, e)
        elif free & 1 and (e == 2 or free & 2):
            op = reflect(zig(e, d))
        else:
            op = link(d, e, free)
        credit = 1 if op.kind in ("L", "D") else 2
        assert last + credit >= 3
        yield op
        last = credit
        free = op.free


def schedule(word, pairs):
    circle = word + "P" * (2 + len(word) % 2)
    n = len(circle)
    out = [pairs[0]]
    ops = []
    run = []

    def flush():
        i, j = out[-1]
        for op in route(run):
            i, j = (i + len(op.left)) % n, (j - len(op.right)) % n
            out.append((i, j))
            ops.append(op)
        run.clear()

    for (i, j), (a, b) in zip(pairs, pairs[1:]):
        d, e = (a - i) % n, (j - b) % n
        if d % 2:
            flush()
            ops.append(switch(d, e))
            out.append((a, b))
        else:
            u = next((t for t in range(3, d - 2, 2) if circle[(i + t) % n] == "H"), 0)
            v = next((t for t in range(3, e - 2, 2) if circle[(j - t) % n] == "H"), 0)
            run.append((d, e, u, v))
    flush()
    assert out[-1] == pairs[-1]
    return out, ops


def stagger(word):
    assert applicable(word)
    if not ceiling(word):
        return [(i, 0) for i in range(len(word))]
    h = [i for i, c in enumerate(word) if c == "H"]
    pairs, low = max(plans(h), key=lambda x: x[1])
    actual, ops = schedule(word, pairs)
    walk = realize(len(word), actual, ops)
    assert score(word, walk) >= low
    return max((walk, star(word)), key=lambda w: score(word, w))
