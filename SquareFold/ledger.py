"""Arbitrary constant-color arms, with bonuses and direction reversal."""

from functools import lru_cache
from itertools import product
from strip import Move, link, mirror, reflect, rise, score, zig
from sparse import realize
from star import star

SHORT = 4


def mark(word, i, j, direction):
    n = len(word)
    d = (direction * (j - i)) % n
    assert d > 0 and d % 2 == 0
    if d == 2:
        return SHORT + int(word[(i + direction) % n] == "H")
    return int(word[(i + direction) % n] == "H") + 2 * int(
        word[(j - direction) % n] == "H"
    )


def weight(a):
    return -2 if a >= SHORT else (a & 1) + (a >> 1)


def flip(a):
    return a if a >= SHORT else (a >> 1) + 2 * (a & 1)


def sides(a, free):
    # New ray, extra H in the middle, lower loop?
    if a >= SHORT:
        yield 1, 0, False
    else:
        if free:
            yield 1, a >> 1, True
        yield 0, a & 1, False


@lru_cache(None)
def transitions(a, b, f):
    u, v = (a & 1 if a < SHORT else 0), (b & 1 if b < SHORT else 0)
    w, x = (a >> 1) & 1, (b >> 1) & 1
    out = []
    if f & 2 and (f & 1 or a >= SHORT):
        out.append((2 * int(b >= SHORT), 1 + w + v, "Z"))
    if f & 1 and (f & 2 or b >= SHORT):
        out.append((int(a >= SHORT), 1 + u + x, "z"))
    if max(a, b) < SHORT:
        out.append((3, u * v + w * x, "L"))
    for (i, y, s), (j, z, t) in product(sides(a, f & 1), sides(b, f & 2)):
        out.append(
            (
                i + 2 * j,
                y + z + (y or int(a == 5)) * (z or int(b == 5)),
                int(s) + 2 * int(t),
            )
        )
    return tuple(out)


def draw(d, e, k):
    if k == "Z":
        return zig(d, e)
    if k == "z":
        return reflect(zig(e, d))
    if k == "L":
        return link(d, e, 0)
    a, p = rise(d, k & 1)
    b, q = rise(e, k & 2)
    return Move(a, mirror(b), p + 2 * q, "D")


def optimize(labels):
    best = {3: 0}
    trail = []
    for a, b in labels:
        nxt = {}
        parent = {}
        for f, val in best.items():
            for g, bonus, k in transitions(a, b, f):
                if val + bonus > nxt.get(g, -1):
                    nxt[g] = val + bonus
                    parent[g] = (f, k)
        best = nxt
        trail.append(parent)
    f = max(best, key=best.get)
    total = best[f]
    plan = []
    for parent in reversed(trail):
        f, code = parent[f]
        plan.append(code)
    return total, plan[::-1]


def count(word, pairs):
    labels = [
        (mark(word, i, k, 1), mark(word, j, l, -1))
        for (i, j), (k, l) in zip(pairs, pairs[1:])
    ]
    bonus, plan = optimize(labels)
    credits = sum(weight(a) + weight(b) for a, b in labels)
    assert 4 * bonus >= 2 * len(labels) + credits
    return sum(abs(i - j) != 1 for i, j in pairs) + bonus, plan


def balanced(word):
    """Retain every minority H. Maximize HH minus twice HHH minus HPH."""
    m, a = sorted([word[::2].count("H"), word[1::2].count("H")])
    if m == a:
        return [i for i, c in enumerate(word) if c == "H"]
    p = int(word[1::2].count("H") == a)
    # Keep the best partial selection for fixed majority count and two-bit suffix.
    states = {(0, 0): 0}
    trail = []
    for i, c in enumerate(word):
        optional = c == "H" and i % 2 == p
        nxt = {}
        parents = {}
        for (k, b), score0 in states.items():
            for v in (0, 1) if optional else (int(c == "H"),):
                t = k + int(optional) * v
                if t > m:
                    continue
                z = (t, 2 * (b & 1) + v)
                value = score0 + v * (int(b & 1) - int(b >> 1) * (1 + int(b & 1)))
                if value > nxt.get(z, -3 * len(word) - 1):
                    nxt[z] = value
                    parents[z] = (k, b)
        states = nxt
        trail.append(parents)
    u = max((s for s in states if s[0] == m), key=states.get)
    out = []
    for i in reversed(range(len(word))):
        if u[1] & 1:
            out.append(i)
        u = trail[i][u]
    return out[::-1]


def inventory(seq):
    h = set(seq)
    return sum(int(i + 1 in h) - int(i + 2 in h) * (1 + int(i + 1 in h)) for i in h)


def halves(seq):
    m = len(seq) // 2
    h = seq + seq
    for i in range(m):
        for p in range(2):
            a = [u for u in h[i : i + m] if u % 2 == p]
            b = [v for v in reversed(h[i + m : i + 2 * m]) if v % 2 != p]
            assert len(a) == len(b)
            if a:
                yield list(zip(a, b))


def ledger(word):
    seq = balanced(word)
    m = len(seq) // 2
    if not m:
        return [(i, 0) for i in range(len(word))]
    circle = word + "P" * (2 + len(word) % 2)
    n = len(circle)
    value, plan, pairs = max(
        ((*count(circle, p), p) for p in halves(seq)), key=lambda x: x[0]
    )
    assert 4 * value >= 3 * m + inventory(seq) - 7
    moves = [
        draw((k - i) % n, (j - l) % n, code)
        for ((i, j), (k, l), code) in zip(pairs, pairs[1:], plan)
    ]
    walk = realize(len(word), pairs, moves)
    assert score(word, walk) >= value
    return max((walk, star(word)), key=lambda x: score(word, x))
