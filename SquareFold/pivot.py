"""Nested X centers with arbitrary Y gaps and three states for the last contact."""

from itertools import groupby
from capacity import match, double, groups
from strip import cap, link, path, rise, score, switch


def step(state, d, e, r):
    """Use the new X arm on the left. r=0 for one partner.
    Returns X and Y paths, final state and extra contacts beyond the rung.
    """
    change = d % 2
    assert e % 2 == change and r >= 0 and r % 2 == 0
    assert min(d, e) >= 3 if change else d >= 4 and e >= 2
    # Exceptions use a single with the last partner, retaining both advances.
    if r and (
        (state == "V" and d == 4 and min(e, r) >= 4) or (state == "R" and d == 3)
    ):
        e += r
        r = 0

    def finish(x, y):
        if not r:
            return x, y, "H", 0
        # X at (a,h), Y_1 one to the right. Turn to the site above X.
        a, h = x[-1]
        assert y[-1] == (a + 1, h)
        b = a + r // 2
        return x, y + path(y[-1], (b, h), (b, h + 1), (a, h + 1)), "V", 1

    def low(dx, h, side):
        # Starts at the origin, ends at (side,h).
        a = side * ((dx - h + 1) // 2)
        assert a * side >= 1
        return path((0, 0), (a, 0), (a, 1), (side, 1), (side, h))

    if state == "H":
        if change:
            op = switch(d, e)
        elif not r:
            op = link(d, e, 0)
        elif e == 2 and d >= 4:
            op = double(d, e, r, 0)
            return op.left, op.right, "H", 1
        else:
            op = link(d, e, 0)
        return finish(op.left, op.right)

    if state == "V" and change:
        # X-arm starts at the old upper Y. The lower arm has both right rays.
        if not r and e >= 5:
            return [(u, v + 1) for u, v in switch(d, 3).left], low(e, 4, 1), "H", 0
        x = [(u, v + 1) for u, v in rise(d - 1, False)[0]] + [(1, 3)]
        y = low(e, 2, 1)
        if not r:
            return x, y, "R", 0
        b = 1 + r // 2
        return x, y + path((1, 2), (b, 2), (b, 3), (2, 3)), "H", 1

    # V with no change, or R with a change. The left arm starts lower.
    if state == "R":
        assert change
        if not r:
            x = low(d, 2, -1)
            y = [(-u, v + 1) for u, v in rise(e - 1, False)[0]] + [(-1, 3)]
            return x, y, "V", 0
        x = low(d, 4, -1)
        y = [(u - 1, v + 1) for u, v in switch(3, e).right]
    else:
        assert state == "V" and not change
        if r >= 4 and e >= 4:
            x = low(d, 5, -1)
            y = [(u - 1, v + 1) for u, v in link(4, e, 0).right]
        else:
            x = low(d, 3, -1)
            y = [(-u, v + 1) for u, v in rise(e, False)[0]]
    return finish(x, y)


def repack(h, p, pairs):
    """Compress each constant-orientation block into doubles then at most one single."""
    yy = [i for i in h if i % 2 != p]
    at = {y: j for j, y in enumerate(yy)}
    assigned = []
    for left, part in groupby(groups(pairs, p), key=lambda t: t[0]):
        block = list(part)
        count = sum(len(ys) for _, _, ys in block)
        y = at[block[0][2][0]]
        advance = -1 if left else 1
        for _, x, _ in block[: (count + 1) // 2]:
            ys = []
            for _ in range(min(2, count)):
                ys.append(yy[y])
                y = (y + advance) % len(yy)
                count -= 1
            assigned.append((left, x, ys))
        assert count == 0
    return assigned


def draw(word, assigned, *, join_ends=False, rewire=False):
    if not assigned:
        return [(j, 0) for j in range(len(word))], [], []
    n = len(word) if join_ends else len(word) + 4 + len(word) % 2
    sites = [None] * n

    def put(i, z):
        assert sites[i] is None
        sites[i] = z

    left, x, ys = assigned[0]
    s = 1 if left else -1
    a = ((s * (x - ys[0])) % n - 1) // 2
    assert a >= 1
    if len(ys) == 1:
        bottom = [(0, 0)] + [(u, -v) for u, v in cap(2 * a + 1)]
    else:
        b = (s * (ys[0] - ys[-1]) % n) // 2
        bottom = [(0, 0)] + path((0, 0), (-a, 0), (-a, -1), (b, -1), (b, 0), (1, 0))
    for i, (u, v) in enumerate(bottom):
        put((x - s * i) % n, (s * u, v))
    state = "H"
    contacts = [(x, y) for y in ys]
    previous = ys[-1]
    losses = []
    shared = False
    for index, (next_left, center, partners) in enumerate(assigned[1:], 1):
        change = left != next_left
        s = 1 if next_left else -1
        i, j = (previous, x) if change else (x, previous)
        d = s * (center - i) % n
        e = s * (j - partners[0]) % n
        r = s * (partners[0] - partners[-1]) % n
        assert d % 2 == e % 2 == change
        base = i if state == "H" else (x if state == "V" else previous)
        u, v = sites[base]
        # If a double would leave V just before a switch to a single,
        # stop at its first Y and share the next group's Y instead.
        if shared:
            assert change and not r and state == "H" and min(d, e) >= 3
            a, b = (d - 1) // 2, (e - 1) // 2
            px = path((0, 0), (-a, 0), (-a, 1), (0, 1))
            py = path((1, 0), (1 + b, 0), (1 + b, 1), (1, 1))
            contacts.extend([(x, partners[0]), (center, previous)])
            out, bonus, shared = "H", 0, False
        else:
            px, py, out, bonus = step(state, d, e, r)
            if rewire:
                assert out != "R"
            if (rewire and out == "V" and index + 1 < len(assigned)
                    and assigned[index + 1][0] != next_left
                    and len(assigned[index + 1][2]) == 1):
                assert r and bonus
                if state == "V" and d == 4 and e >= 4:
                    # The short rise leaves no right ray. Keep just the last Y.
                    px, py, out, bonus = step(state, d, e + r, 0)
                else:
                    if state == "V" and e >= 4:
                        # Force the height-four rise even if r was only two.
                        px, py, _, _ = step(state, d, e, 4)
                    py = py[:e]
                    partners = partners[:1]
                    r, bonus, out, shared = 0, 0, "H", True
        assert len(px) == d and len(py) == e + r
        for k, t, arm in ((i, s, px), (j, -s, py)):
            for offset, (a, b) in enumerate(arm, 1):
                put((k + t * offset) % n, (u + s * a, v + b))
        if r and not bonus:
            losses.append((state, partners[0] if state == "V" else previous, x, center))
        contacts.extend((center, y) for y in partners[-1 - bonus :])
        left, x, previous, state = next_left, center, partners[-1], out

    length = s * (previous - x) % n
    assert length >= 3 and length % 2
    u, v = sites[x]
    for k, (a, b) in enumerate(cap(length)[:-1], 1):
        if state == "V":
            z = u - s * b, v + a
        elif state == "R":
            z = u + s * b, v - a
        else:
            z = u + s * a, v + b
        put((x + s * k) % n, z)
    assert None not in sites
    return sites[: len(word)], contacts, losses


def cost(h, p):
    hs = set(h)
    centers = [i for i in h if i % 2 == p]
    isolated = [i for i in h if i % 2 != p and i + 2 not in hs and i - 2 not in hs]
    # Maximum number of disjoint length-four pairs, on a union of paths.
    used = set()
    for i in centers:
        if i not in used and i + 4 in hs:
            used.add(i + 4)
    fours = len(used)
    return min(len(isolated), fours)


def construct(word, h, p, pairs, join_ends=False):
    plan = repack(h, p, pairs)
    original = draw(word, plan, join_ends=join_ends)
    if not original[2]:
        return original
    other = draw(word, plan, join_ends=join_ends, rewire=True)
    return max((original, other), key=lambda opt: len(opt[1]))


def fold(word, h, p):
    pairs = match(h, p)
    walk, contacts, losses = construct(word, h, p, pairs)
    assert len(contacts) + len(losses) >= len(pairs)
    assert len(contacts) >= len(pairs) - cost(h, p)
    assert score(word, walk) >= len(contacts)
    return walk


def joined(word, h, p):
    """Use two unselected endpoint H's as one additional contact."""
    n = len(word)
    assert n >= 4 and n % 2 == 0 and word[0] == word[-1] == "H"
    assert all(2 <= i <= n - 3 for i in h)
    pairs = match(h, p)
    if not pairs:
        return [(0, 0)] + cap(n - 1)
    walk, contacts, losses = construct(word, h, p, pairs, True)
    assert len(contacts) + len(losses) >= len(pairs)
    assert len(contacts) >= len(pairs) - cost(h, p)
    assert score(word, walk) >= len(contacts) + 1
    return walk


def candidate(word):
    """For each choice of center color, omit adjacent sites before matching."""
    h = [i for i, c in enumerate(word) if c == "H" and (not i or word[i - 1] == "P")]
    hs = set(h)
    out = []
    for p in (0, 1):
        keep = set()
        for i in h:
            if i % 2 != p or i - 2 not in keep:
                keep.add(i)
        chosen = h if len(keep) == len(hs) else [i for i in h if i in keep]
        out.append(fold(word, chosen, p))
        if len(word) >= 4 and len(word) % 2 == 0 and word[0] == word[-1] == "H":
            inner = [i for i in chosen if 2 <= i <= len(word) - 3]
            out.append(joined(word, inner, p))
    return max(out, key=lambda v: score(word, v))
