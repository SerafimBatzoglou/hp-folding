"""A three-contact switch with one intervening H or a long partner gap."""

from typing import NamedTuple

from strip import path


class Solo(NamedTuple):
    g: int
    h: int
    e: int
    b: int


def moves(g, h, e, b):
    """Normalized start at old Y, X. A zero g means no intervening H."""
    assert e >= 3 and h >= 3 and e % 2 == h % 2 == 1
    assert g >= 0 and b >= 4 and g % 2 == b % 2 == 0
    t = (h - 1) // 2
    a = g // 2
    if not g:
        assert e == 3 and b >= 6
        u = (b - 4) // 2
        left = path((0, 0), (-t, 0), (-t, 1), (0, 1), (0, 3))
        right = path((1, 0), (1, 1), (2, 1), (2, 0), (2+u, 0),
                     (2+u, 2), (1, 2), (1, 3))
    elif e >= 5:
        u, v = (e - 5) // 2, (b - 2) // 2
        left = path((0, 0), (1-a, 0), (1-a, 1), (1, 1), (1, 3),
                    (2-t, 3), (2-t, 4), (1, 4), (1, 6))
        right = path((1, 0), (2+u, 0), (2+u, 1), (2, 1), (2, 4),
                     (2+v, 4), (2+v, 5), (2, 5), (2, 6))
    elif g == 2:
        assert b == 4
        left = path((0, 0), (-2-t, 0), (-2-t, 1), (-2, 1), (-2, 3))
        right = path((1, 0), (2, 0), (2, 1), (-1, 1), (-1, 3))
    else:
        assert b == 4
        left = path((0, 0), (-a, 0), (-a, 1), (-2, 1), (-2, 2),
                    (-2-t, 2), (-2-t, 3), (-1, 3), (-1, 4))
        right = path((1, 0), (2, 0), (2, 1), (0, 1), (0, 4))
    return left, right


def claims(kind, i, j, x, s, n):
    first, partner = (x - 2*s) % n, (j - s*kind.e) % n
    if not kind.g:
        return [(first, i), (j, partner)]
    mid = (i + s*kind.g) % n
    if kind.e >= 5:
        return [(j, mid), (first, partner)]
    return [(first, mid), (j, partner)]


def prefix(word, n, s, x, y, i, d, e, b):
    if b < 4:
        return None
    if e == 3 and b >= 6:
        g = 0
    else:
        g = next((j for j in range(2, d-4, 2)
                  if (i+s*j) % n < len(word) and word[(i+s*j) % n] == "H"), None)
        if g is None:
            return None
    return (s, x, y, y, d, e+b, 0, Solo(g, d-g-2, e, b), 3), 3
