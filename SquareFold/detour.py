"""Same-arm contacts for HPH at prescribed ends of parity runs."""

from sparse import plans, realize, ceiling
from star import star
from strip import Move, path, reflect, switch, link, zig, score


def directions(word):
    if "HH" in word:
        return []
    h = [i for i, c in enumerate(word) if c == "H"]
    # For each parity 0 or 1, choose that color to read clockwise.
    # A short gap must end its color run in the chosen reading.
    out = []
    for forward in [0, 1]:
        for k, (i, j) in enumerate(zip(h, h[1:])):
            if j - i != 2:
                continue
            neighbor = h[(k + 2) % len(h)] if i % 2 == forward else h[k - 1]
            if (i - neighbor) % 2 == 0:
                break
        else:
            out.append(forward)
    return out


def hook(d, e, u):
    # The skipped H, u steps along the left arm, contacts the old left H.
    assert u % 2 and 3 <= u <= d - 3 and e % 2 == 0 and e >= 4
    a, b = (u - 1) // 2, (d - u - 3) // 2
    return Move(
        path(
            (0, 0), (-a, 0), (-a, 1), (0, 1), (0, 2), (-b, 2), (-b, 3), (0, 3), (0, 4)
        ),
        link(4, e, 0).right,
        3,
        "H",
    )


def backward(move):
    x, y = move.left[-1]

    def arm(p, start):
        return [(a - x, y - b) for a, b in reversed([start] + p[:-1])]

    # Use only where the full run has already been scheduled.
    return Move(arm(move.left, (0, 0)), arm(move.right, (1, 0)), None, "reverse")


def segment(circle, pairs, direction):
    n = len(circle)
    f = 3
    steps = []
    for (i, j), (a, b) in zip(pairs, pairs[1:]):
        d, e = (direction * (a - i)) % n, (direction * (j - b)) % n
        assert d % 2 == e % 2 == 0
        if f & 2 and (d == 2 or f & 1):
            op = zig(d, e)
        elif f & 1 and (e == 2 or f & 2):
            op = reflect(zig(e, d))
        elif f == 1 and min(d, e) >= 4 and steps[-1].kind == "D":
            u = next(
                t for t in range(3, d - 2, 2) if circle[(i + direction * t) % n] == "H"
            )
            op = hook(d, e, u)
        elif f == 2 and min(d, e) >= 4 and steps[-1].kind == "D":
            u = next(
                t for t in range(3, e - 2, 2) if circle[(j - direction * t) % n] == "H"
            )
            op = reflect(hook(e, d, u))
        else:
            op = link(d, e, f)
        steps.append(op)
        f = op.free
    return steps


def schedule(word, pairs, forward):
    circle = word + "P" * (2 + len(word) % 2)
    n = len(circle)
    moves = []
    start = 0
    for k in range(1, len(pairs) + 1):
        i, j = pairs[k - 1]
        if k < len(pairs) and (i - pairs[k][0]) % 2 == 0:
            continue
        run = pairs[start:k]
        if i % 2 == forward:
            ops = segment(circle, run, 1)
        else:
            ops = [backward(m) for m in reversed(segment(circle, run[::-1], -1))]
        moves.extend(ops)
        if k < len(pairs):
            a, b = pairs[k]
            moves.append(switch((a - i) % n, (j - b) % n))
        start = k
    return moves


def detour(word):
    forward = directions(word)[0]
    if not ceiling(word):
        return [(i, 0) for i in range(len(word))]
    hs = [i for i, c in enumerate(word) if c == "H"]
    pairs, low = max(plans(hs), key=lambda x: x[1])
    walk = realize(len(word), pairs, schedule(word, pairs, forward))
    assert score(word, walk) >= low
    return max((walk, star(word)), key=lambda w: score(word, w))
