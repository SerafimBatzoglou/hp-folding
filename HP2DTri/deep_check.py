"""Direct checks of the directed extension in DEEP.md."""

from itertools import product
from random import Random
from strip_check import check_moves, text
from strip import plan
from rows import bounds
from checks import audit
from deep import SPECIAL, moves, interior, column
from strip_cover import generate, verify


def geometry():
    tested = 0
    for w in SPECIAL:
        for n in range(2, 102):
            for side in (0, 1):
                g = w[:-1] + (n,)
                if side:
                    g = g[::-1]
                p = interior(g, side, None)
                audit(text(g), [(0, 0)] + p + [(1, 0)])
                assert all(y * (2 * side - 1) > 0 for x, y in p)
                l, r = (-1, 0 if len(g) == 2 else 1)
                if side:
                    l, r = -r, -l
                assert set(x - side for x, y in p) == set(range(l, r + 1))
                tested += 1
    print(tested, "directional interiors")
    check_moves(moves, interior)


def test(g, head=0, tail=0):
    w = "P" * head + text(g) + "P" * tail
    v = audit(w, column(w))
    r = plan(g, moves)[0] + sum(x > 0 for x in g)
    runs = sum(y == 0 and x != 0 for x, y in zip((1,) + g, g))
    longs = sum(x >= 2 for x in g)
    assert v >= r
    assert 80 * r >= 99 * len(g) - 24 * (runs + longs) - 151
    if len(g) >= 102:
        assert 5 * r >= 3 * bounds(w)[2]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    geometry()
    tested = 0
    for k in range(10):
        for g in product(range(3), repeat=k):
            test(g)
            tested += 1
    rng = Random(791)
    for k in range(250):
        g = tuple(rng.choices([0, 0, 0, 0, 1, 2, 3, 20], k=102 + k % 50))
        test(g, k % 9, k % 13)
        tested += 1
    print(tested, "whole walks")
    verify(generate(moves, 8, 3, 96, -320), moves, 8, 3, -151)
