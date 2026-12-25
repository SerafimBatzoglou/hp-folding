"""Construct paths from runs of unit directions, independent of Lean's time cases."""

from collections import Counter
from itertools import product


def walk(origin, runs):
    x, y = origin
    yield x, y
    for dx, dy, n in runs:
        assert n >= 0
        for _ in range(n):
            x += dx
            y += dy
            yield x, y


def check(path, allowed):
    assert len(set(path)) == len(path)
    counts = Counter()
    for (x, y), (a, b) in zip(path, path[1:]):
        assert abs(x - a) + abs(y - b) == 1
        if y != b:
            assert x in allowed
            counts[max(y, b)] += 1
    assert max(counts.values()) <= 4
    return max(counts.values())


def main():
    sizes = list(range(1, 8)) + [20, 127]
    n = peak = 0
    for u, v in product(sizes, repeat=2):
        base = [(0, -1, u), (1, 0, 1), (0, 1, u)]
        for x in [0, 1]:
            p = list(
                walk(
                    (-11, 0),
                    [(1, 0, 11)]
                    + base
                    + [(1, 0, v + x - 1), (0, 1, 1), (-1, 0, v), (0, 1, 13)],
                )
            )
            for q in (p, p[::-1]):
                peak = max(peak, check(q, {0, 1, v + x, x}))
                n += 1
        for z in sizes:
            p = list(
                walk(
                    (0, 0),
                    base
                    + [
                        (1, 0, v - 1),
                        (0, 1, 1),
                        (-1, 0, v),
                        (0, 1, z - 1),
                        (-1, 0, 1),
                        (0, -1, z),
                        (-1, 0, 13),
                    ],
                )
            )
            peak = max(peak, check(p, {0, 1, v, -1}))
            n += 1
    print(n, "paths checked, peak crossing count", peak)


if __name__ == "__main__":
    main()
