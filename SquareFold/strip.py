"""Two growing arms of a square-lattice HP cycle. All coordinates are literal."""

from typing import NamedTuple


class Move(NamedTuple):
    left: list
    right: list
    free: int  # low bit for the left outer ray, high bit for the right
    kind: str


def path(*vertices):
    """List unit steps via the given points, omitting the starting point."""
    x, y = vertices[0]
    out = []
    for a, b in vertices[1:]:
        assert x == a or y == b
        while x != a or y != b:
            x += (a > x) - (a < x)
            y += (b > y) - (b < y)
            out.append((x, y))
    return out


def mirror(p):
    return [(1 - x, y) for x, y in p]


def reflect(move):
    a, b, f, k = move
    return Move(mirror(b), mirror(a), (f >> 1) + 2 * (f & 1), k.lower())


def rise(d, free):
    """Rise two. A loop may use the old level when its outer ray is clear."""
    t = d // 2 - 1
    if not t:
        return [(0, 1), (0, 2)], 1
    if free:
        return path((0, 0), (-t, 0), (-t, 1), (0, 1), (0, 2)), 1
    return path((0, 0), (0, 1), (-t, 1), (-t, 2), (0, 2)), 0


def link(d, e, f):
    """Make one new contact by climbing two or four levels."""
    if min(d, e) >= 4:

        def arm(a):
            t = (a - 4) // 2
            return path((0, 0), (0, 1), (-t, 1), (-t, 2), (0, 2), (0, 4))

        return Move(arm(d), mirror(arm(e)), 3, "L")
    a, x = rise(d, f & 1)
    b, y = rise(e, f & 2)
    return Move(a, mirror(b), x + 2 * y, "D")


def zig(d, e):
    """Slide one column to the right. Left slot needed iff d>2, right always."""
    a = d // 2 - 1
    b = e // 2 - 1
    return Move(
        path((0, 0), (-a, 0), (-a, 1), (1, 1)),
        path((1, 0), (2 + b, 0), (2 + b, 1), (2, 1)),
        2 * (b == 0),
        "Z",
    )


def mixed(d, e):
    """Left gap d>=4. Right gaps 2 and e. No slots needed."""
    a = d // 2 - 2
    b = e // 2 - 1
    return Move(
        path((0, 0), (0, 1), (-a, 1), (-a, 2), (0, 2), (0, 3), (1, 3)),
        path((1, 0), (1, 2), (2 + b, 2), (2 + b, 3), (2, 3)),
        2 * (b == 0),
        "M",
    )


def cap(n):
    """Close a remaining interval of n odd steps above the last rung."""
    h = n // 2
    return path((0, 0), (0, h), (1, h), (1, 0))


def score(word, vertices):
    """Independent physical score and feasibility checks, including free ends."""
    assert len(vertices) == len(word) and len(set(vertices)) == len(vertices)
    assert all(
        abs(x - a) + abs(y - b) == 1 for (x, y), (a, b) in zip(vertices, vertices[1:])
    )
    assert set(word) <= set("HP")
    h = {v for v, c in zip(vertices, word) if c == "H"}
    return sum(((x + 1, y) in h) + ((x, y + 1) in h) for x, y in h) - sum(
        a == b == "H" for a, b in zip(word, word[1:])
    )


def switch(d, e):
    def arm(t):
        if min(d, e) >= 3:
            a = (t - 3) // 2
            return path((0, 0), (0, 1), (-a, 1), (-a, 2), (0, 2), (0, 3))
        a = (t - 1) // 2
        return path((0, 0), (-a, 0), (-a, 1), (0, 1))

    free = 3 if min(d, e) >= 3 else int(d == 1) + 2 * int(e == 1)
    return Move(arm(d), mirror(arm(e)), free, "P")
