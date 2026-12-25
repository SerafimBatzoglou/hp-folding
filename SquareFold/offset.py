"""Compensate an interior short gap by an HPH flanked by rich gaps."""

from functools import lru_cache
from itertools import product
from detour import hook
from ledger import halves
from sparse import realize
from stagger import bridge
from star import star
from strip import Move, reflect, zig, link, score


def gap(circle, i, j, sign=1):
    n = len(circle)
    length = (sign * (j - i)) % n or n
    if length == 2:
        return "S", 2, 0
    u = next(
        (s for s in range(3, length - 2, 2) if circle[(i + sign * s) % n] == "H"), 0
    )
    return ("R" if u else "L"), length, u


def credit(a, b):
    return int(a + b in ("SR", "RS")) - int(b == "S")


def potential(circle, positions):
    z = [gap(circle, i, j)[0] for i, j in zip(positions, positions[1:] + positions[:1])]
    return sum(credit(a, b) for a, b in zip(z, z[1:] + z[:1]))


def select(circle, p, m):
    # Cyclic DP on (last label, current label if chosen here).
    n = len(circle)
    top = -2 * n
    for initial in product("SLR", repeat=2):
        start = (0, *initial)
        states = {start: 0}
        trace = []
        for i in range(p, n, 2):
            parent = {}
            nxt = {}
            for old, value in states.items():
                k, a, b = old
                newgap = (
                    "L"
                    if b == "S"
                    else ("R" if b == "R" or circle[i - 1] == "H" else "L")
                )
                skip = (k, a, newgap)
                if value > nxt.get(skip, -2 * n):
                    nxt[skip] = value
                    parent[skip] = old
                if k < m and circle[i] == "H":
                    take = (k + 1, b, "S")
                    z = value + credit(a, b)
                    if z > nxt.get(take, -2 * n):
                        nxt[take] = z
                        parent[take] = old
            trace.append(parent)
            states = nxt
        end = (m, *initial)
        if end not in states or states[end] <= top:
            continue
        top = states[end]
        chosen = []
        for i, parent in reversed(list(enumerate(trace))):
            prev = parent[end]
            if end[0] > prev[0]:
                chosen.append(p + 2 * i)
            end = prev
        best = chosen[::-1]
    assert potential(circle, best) == top
    return best


def balanced(circle):
    x, y = sorted(
        ([i for i in range(p, len(circle), 2) if circle[i] == "H"] for p in [0, 1]),
        key=len,
    )
    if not x:
        return [], 0
    if len(y) > len(x):
        y = select(circle, y[0] % 2, len(x))
    return sorted(x + y), potential(circle, x) + potential(circle, y)


@lru_cache(None)
def moves(t, f):
    a, b = t
    out = []
    if f & 2 and (f & 1 or a == "S"):
        out.append((2 * int(b == "S"), 1, "Z"))
    if f & 1 and (f & 2 or b == "S"):
        out.append((int(a == "S"), 1, "z"))
    if "S" in t:
        out.append((f | int(a == "S") | 2 * int(b == "S"), 0, "D"))
    else:
        use = f & (int(a == "R") + 2 * int(b == "R"))
        out.append((3, int(bool(use & 1)) + int(bool(use & 2)), str(use)))
    return tuple(out)


@lru_cache(None)
def block(t, u):
    if (t, u) in (("RS", "SR"), ("SR", "RS")):
        return 2, "B"
    return max(
        (x + y, k + l) for f, x, k in moves(t, 3) for g, y, l in moves(u, f) if g == 3
    )


def grouping(labels, offset):
    n = len(labels)
    codes = []
    val = 0
    if offset and n:
        x, k = max((x, k) for g, x, k in moves(labels[0], 3) if g == 3)
        codes.append(k)
        val += x
    i = offset
    while i + 1 < n:
        x, k = block(labels[i], labels[i + 1])
        codes.append(k)
        val += x
        i += 2
    if i < n:
        x, k = max((x, k) for g, x, k in moves(labels[i], 3))
        codes.append(k)
        val += x
    return val, "".join(codes)


def draw(gaps, codes):
    f = 3
    i = 0
    ops = []
    for k in codes:
        d, e, u, v = gaps[i]
        if k == "B":
            if u:
                ops.extend(bridge(gaps[i], gaps[i + 1]))
            else:
                a, b, r, s = gaps[i + 1]
                ops.extend(map(reflect, bridge((e, d, v, u), (b, a, s, r))))
            f = 3
            i += 2
            continue
        if k == "Z":
            op = zig(d, e)
        elif k == "z":
            op = reflect(zig(e, d))
        elif k == "D" or k == "0":
            op = link(d, e, f)
        elif k == "1":
            op = hook(d, e, u)
        elif k == "2":
            op = reflect(hook(e, d, v))
        else:
            assert k == "3"
            op = Move(hook(d, e, u).left, reflect(hook(e, d, v)).right, 3, "both")
        ops.append(op)
        f = op.free
        i += 1
    assert i == len(gaps)
    return ops


def arms(circle, pairs):
    best = -1
    for p in (pairs, [(j, i) for i, j in reversed(pairs)]):
        labels = []
        gaps = []
        for (i, j), (k, l) in zip(p, p[1:]):
            a, d, u = gap(circle, i, k)
            b, e, v = gap(circle, j, l, -1)
            labels.append(a + b)
            gaps.append((d, e, u, v))
        for h in (0, 1):
            val, codes = grouping(labels, h)
            if val > best:
                best = val
                plan = (p[0], gaps, codes)
    charge = 0
    for row in zip(*labels):
        charge += (
            2 * sum(credit(a, b) for a, b in zip(row, row[1:]))
            - int(row[0] == "S")
            + int(row[-1] == "S")
        )
    assert 4 * best >= 2 * len(labels) + charge
    return best + sum(abs(i - j) != 1 for i, j in pairs), plan


def rebuild(n, plan):
    (i, j), gaps, codes = plan
    ops = draw(gaps, codes)
    pairs = [(i, j)]
    N = n + 2 + n % 2
    for move in ops:
        i, j = (i + len(move.left)) % N, (j - len(move.right)) % N
        pairs.append((i, j))
    return realize(n, pairs, ops)


def offset(word):
    circle = word + "P" * (2 + len(word) % 2)
    seq, pay = balanced(circle)
    if not seq:
        return [(i, 0) for i in range(len(word))]
    m = len(seq) // 2
    val, plan = max((arms(circle, p) for p in halves(seq)), key=lambda v: v[0])
    c = min(
        int(abs(seq[i] - seq[i - 1]) == 1) + int(abs(seq[i + m] - seq[i + m - 1]) == 1)
        for i in range(m)
    )
    assert 4 * val >= 3 * m + pay - 6 - 2 * c, (word, seq, pay, val)
    walk = rebuild(len(word), plan)
    assert score(word, walk) >= val
    return max((walk, star(word)), key=lambda x: score(word, x))
