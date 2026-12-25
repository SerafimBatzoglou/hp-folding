"""Exhaust physical transitions and test whole cyclic selections."""

from itertools import product
from collections import Counter
from random import Random
from detour import hook, directions, detour, schedule
from sparse import ceiling, plans, realize
from strip import reflect, score
from check_tiles import check


def tile_test():
    count = 0
    for u, v, e in product(range(3, 26, 2), range(3, 26, 2), range(4, 26, 2)):
        op = hook(u + v, e, u)
        assert len(op.left) == u + v and len(op.right) == e
        assert op.left[u - 1] == (0, 1)
        check(op, 1)
        check(reflect(op), 2)
        count += 2
    return count


def cases():
    for n in range(1, 10):
        for gaps in product([2, 3, 4], repeat=n - 1):
            w = "H" + "".join("P" * (d - 1) + "H" for d in gaps)
            if directions(w):
                yield w
    rng = Random(308)
    for _ in range(500):
        # Alternate runs, with a possible HPH on the last gap of each
        # clockwise run and first gap of each counterclockwise run.
        w = "P" * rng.randrange(4) + "H"
        for k in range(2 * rng.randint(1, 5)):
            if k:
                w += "P" * (2 * rng.randint(1, 8)) + "H"
            n = rng.randrange(6)
            for j in range(n):
                short = j == (0 if k % 2 else n - 1) and rng.randrange(4) != 0
                w += "P" * (1 if short else 2 * rng.randint(2, 10) - 1) + "H"
        w += "P" * rng.randrange(4)
        assert directions(w)
        yield w


def run():
    print(tile_test(), "same-arm moves")
    stats = Counter()
    for w in cases():
        stats["words"] += 1
        m = min(w[::2].count("H"), w[1::2].count("H"))
        s = score(w, detour(w))
        assert 8 * s >= 3 * min(ceiling(w), m * (w.count("H") - m)), (w, s)
        if not m:
            continue
        for p in directions(w):
            for pairs, low in plans([i for i, c in enumerate(w) if c == "H"]):
                ops = schedule(w, pairs, p)
                walk = realize(len(w), pairs, ops)
                assert score(w, walk) >= low
                stats["schedules"] += 1
                stats.update(t.kind for t in ops)
    print(stats)
    assert stats["H"] and stats["h"] and stats["reverse"]


if __name__ == "__main__":
    run()
