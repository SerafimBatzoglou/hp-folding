"""Differential checks of the replay accelerations on grid cycles and masks."""

from itertools import combinations
from random import Random
from replay_books import contact_count
from replay_sheets import ranks


def pairs(v, T):
    return sum(
        abs(v[i][0] - v[j][0]) + abs(v[i][1] - v[j][1]) == 1
        for i, j in combinations(T, 2)
        if 1 < j - i < len(v) - 1
    )


def audit():
    assert __debug__
    rng = Random(23811)
    count = 0
    for n in range(2, 9):
        v = [(x, 0) for x in range(n)] + [(x, 1) for x in reversed(range(n))]
        for mask in range(1 << len(v)):
            sites = [i for i in range(len(v)) if mask >> i & 1]
            assert contact_count(v, sites) == pairs(v, sites)
            count += 1
    # The representative contact equation also holds for arbitrary
    # injective orderings, even when consecutive sites need not be adjacent.
    vertices = [(x, y) for x in range(-6, 6) for y in range(-5, 5)]
    for _ in range(1024):
        rng.shuffle(vertices)
        sites = [i for i in range(len(vertices)) if rng.getrandbits(1)]
        assert contact_count(vertices, sites) == pairs(vertices, sites)
        count += 1
    cases = [v << k for k in range(0, 128, 8) for v in range(256)]
    cases.extend(rng.getrandbits(128) for _ in range(16000))
    for bits in cases:
        assert ranks(bits) == tuple(i for i in range(128) if bits >> i & 1)
    print(count, "labeled configurations,", len(cases), "rank masks")


if __name__ == "__main__":
    audit()
