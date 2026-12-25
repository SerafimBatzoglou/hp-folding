"""Exhaustively test small lengths and every admissible incoming slot mask."""

from strip import link, zig, mixed, reflect, switch
from itertools import product


def check(move, f):
    a, b, g, k = move
    end, height = a[-1]
    assert b[-1] == (end + 1, height)
    sites = {(0, 0), (1, 0)}
    for arm, start in ((a, (0, 0)), (b, (1, 0))):
        x, y = start
        for i, j in arm:
            assert (i, j) not in sites and abs(i - x) + abs(j - y) == 1
            assert 0 <= j <= height and (j or (f & (1 if i < 0 else 2)))
            assert (
                j < height
                or (not (g & 1) or end <= i)
                and (not (g & 2) or i <= end + 1)
            )
            sites.add((i, j))
            x, y = i, j
    if k.upper() == "Z":
        assert a[-1] == (1, 1) if k == "Z" else b[-1] == (0, 1)
    if k.upper() == "M":
        assert (
            a[-1] == (1, 3) and b[1] == (1, 2)
            if k == "M"
            else b[-1] == (0, 3) and a[1] == (0, 2)
        )


def run():
    count = 0
    for d, e, f in product(range(2, 50, 2), range(2, 50, 2), range(4)):
        moves = [(link(d, e, f), d, e)]
        if f & 2 and (f & 1 or d == 2):
            moves.append((zig(d, e), d, e))
        if f & 1 and (f & 2 or e == 2):
            moves.append((reflect(zig(e, d)), d, e))
        if d >= 4:
            moves.append((mixed(d, e), d, e + 2))
        if e >= 4:
            moves.append((reflect(mixed(e, d)), d + 2, e))
        for move, u, v in moves:
            check(move, f)
            assert (len(move.left), len(move.right)) == (u, v)
            count += 1
    for d, e, f in product(range(1, 50, 2), range(1, 50, 2), range(4)):
        if min(d, e) >= 3 or ((d == 1 or f & 1) and (e == 1 or f & 2)):
            move = switch(d, e)
            check(move, f)
            assert (len(move.left), len(move.right)) == (d, e)
            count += 1
    print(count, "move tests passed")


if __name__ == "__main__":
    run()
