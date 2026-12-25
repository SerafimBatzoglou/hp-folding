"""Adversarial coordinate checks for BOUNDARY.md. Exact integer arithmetic."""

from collections import Counter
from itertools import combinations
from random import Random

DIRS = (1, 1j, -1, -1j)


def test(v, stats):
    # Left side is active. A right turn exposes an extra edge on that side.
    m = (len(v) - 1) // 2
    cells = set(v)
    assert len(cells) == len(v) == 2 * m + 1
    step = [b - a for a, b in zip(v, v[1:])]
    assert all(d in DIRS for d in step)
    turn = 0
    slots = set()
    for k, d in enumerate(step):
        p = v[k + k % 2]
        slots.add(p + 1j * d)
        if k:
            before = step[k - 1]
            if d == -1j * before:
                turn += 1
                if k % 2:
                    slots.add(v[k] + 1j * (d + before))
            if d == 1j * before:
                turn -= 1
    slots -= cells
    assert len(slots) <= m + 1 + turn
    assert turn**2 < 32 * m
    # Build the actual sector of active neighbors independently by rotating
    # from the outgoing edge to the reverse incoming edge around each H.
    targets = Counter()
    for k in range(1, len(v), 2):
        direction = 1j * step[k]
        while direction != -step[k - 1]:
            p = v[k] + direction
            if p not in cells:
                targets[p] += 1
            direction *= 1j
    # Allow the opposing arm to use ANY two remaining ports, forgetting
    # geometric constraints and connections between its successive sites.
    for a, degree in targets.items():
        available = {a + d for d in DIRS} - cells
        for s, t in combinations(available, 2):
            assert int(s in slots) + int(t in slots) >= degree
            stats["port choices"] += 1
    stats["paths"] += 1
    stats["tight"] += len(slots) == m + 1 + turn


def exhaustive(v, n, stats):
    if len(v) % 2:
        test(v, stats)
    if len(v) == n + 1:
        return
    for d in DIRS:
        if v[-1] + d not in v:
            exhaustive(v + [v[-1] + d], n, stats)


def spirals(stats):
    rng = Random(3729)
    for width in (1, 2, 4, 9):
        for orientation in (1j, -1j):
            for offset in (0, 1):
                walk = [0]
                d = 1
                for k in range(1, 65):
                    for _ in range((1 + (k - 1) // 2) * width):
                        walk.append(walk[-1] + d)
                    d *= orientation
                    if k % 8 == 0:
                        v = walk[offset : len(walk) - offset]
                        test(v, stats)
                        test(v[::-1], stats)
    for _ in range(1000):
        walk = [0]
        while len(walk) <= 300:
            choices = [walk[-1] + d for d in DIRS if walk[-1] + d not in walk]
            if not choices:
                break
            walk.append(rng.choice(choices))
        test(walk[: (len(walk) - 1) // 2 * 2 + 1], stats)


if __name__ == "__main__":
    stats = Counter()
    exhaustive([0, 1], 12, stats)
    print("through twelve steps", stats)
    spirals(stats)
    print("including spirals and random paths", stats)
