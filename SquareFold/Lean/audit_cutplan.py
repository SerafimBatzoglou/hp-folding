"""Stress-test crossing counts by building unit steps from runs, without Lean paths."""

from collections import Counter
from random import Random


def extend(p, x, y):
    u, v = p[-1]
    assert u == x or v == y
    while u != x or v != y:
        u += (u < x) - (u > x)
        v += (v < y) - (v > y)
        p.append((u, v))


def arch(x, y, sign, d):
    p = [(x, y)]
    extend(p, x, y + sign * d)
    extend(p, x + 1, y + sign * d)
    extend(p, x + 1, y)
    return p


def arm(points, out, steps):
    for length in steps:
        x, y = points[-1]
        extend(points, x + out * length, y)
        extend(points, x + out * length, y + 1)
        extend(points, x, y + 1)


def check(rng, m):
    left = [(0, 0)]
    right = [(1, 0)]
    for _ in range(m):
        a, b = [rng.choice([0, 1, 2, 8, 31]) for _ in range(2)]
        typ = rng.randrange(3)
        if typ == 0:
            arm(left, -1, [a])
            arm(right, 1, [b])
        elif typ == 1:
            arm(left, -1, [a, 0, b, 0])
            arm(right, 1, [b, 0, a, 0])
        else:
            x, y = left[-1]
            z = x + rng.choice([-1, 1])
            for p, i, j in [(left, x - a - 1, z), (right, x + 2 + b, z + 1)]:
                extend(p, i, y)
                extend(p, i, y + 1)
                extend(p, j, y + 1)
        arm(left, -1, [0, b, 0])
        arm(right, 1, [0, a, 0])
    top = arch(*left[-1], 1, rng.randrange(13))
    base = arch(0, 0, -1, rng.randrange(13))
    loop = left[:-1] + top[:-1] + right[:0:-1] + base[:0:-1]
    assert len(set(loop)) == len(loop)
    start = rng.randrange(len(loop))
    n = rng.choice([0, 1, len(loop), rng.randrange(len(loop))])
    peak = 0
    for path in (loop + loop[:1], (loop + loop)[start : start + n]):
        crossings = Counter()
        for (x, y), (u, v) in zip(path, path[1:]):
            assert abs(x - u) + abs(y - v) == 1
            if y != v:
                crossings[max(y, v)] += 1
        peak = max(peak, max(crossings.values(), default=0))
        assert peak <= 12
    return len(loop), peak


if __name__ == "__main__":
    rng = Random(4099)
    results = [check(rng, m) for m in (1, 2, 5, 20, 100) for _ in range(80)]
    print(
        len(results),
        "loops and restrictions,",
        sum(n for n, _ in results),
        "steps, max cut",
        max(t for _, t in results),
    )
