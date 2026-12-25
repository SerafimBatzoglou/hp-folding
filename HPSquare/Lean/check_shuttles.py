"""Independent small-grid regression for SquareHP.Shuttles.

Generate center lines directly, with no cuts at the gates. Intersect
the offset lines, then walk every lattice edge, including the turns.
These deliberately compressed tests stress the geometry. They are
not instances of the full word generator. See also ../check_passes.py.
"""

from collections import Counter
from itertools import pairwise, permutations


def sign(x):
    return (x > 0) - (x < 0)


def trace(points, lane):
    # Derive each corner from the incoming and outgoing directions.
    headings = []
    for (x, y), (u, v) in pairwise(points):
        assert (x == u) != (y == v)
        headings.append((sign(u - x), sign(v - y)))
    assert headings[0] == headings[-1] == (-1, 0)
    turns = [headings[0]]
    for a, b in pairwise(headings):
        assert a[0] * b[0] + a[1] * b[1] == 0
        turns.append((a[0] + b[0], a[1] + b[1]))
    turns.append(headings[-1])
    corners = [(x - lane * v, y + lane * u)
               for (x, y), (u, v) in zip(points, turns, strict=True)]
    yield corners[0]
    for ((x, y), (u, v)), (dx, dy) in zip(pairwise(corners), headings, strict=True):
        length = abs(u - x) + abs(v - y)
        assert length and (x + length * dx, y + length * dy) == (u, v)
        for j in range(1, length + 1):
            yield x + j * dx, y + j * dy


def check(order, stats):
    k = len(order)
    # Visit numbers are zero-based here. Columns are indexed left to right.
    visit = [order.index(j) for j in range(k)]
    width = 24 * k + 23
    left = [12 + (width + 3) * j for j in range(k)]
    right = [x + width for x in left]
    depth = [12 * k + 13 + j for j in range(k)]
    outer = right[-1] + 12
    mid = {(left[j] + right[j]) // 2: 6 * (2 * visit[j] + 1) + 2 for j in range(k)}
    taken = set()
    for i, (source, target) in enumerate(pairwise(order)):
        first = 2 * i + 1
        points = [(left[source], 6 * first)]
        # Closed form counts the two turns and the three sweeps by gates.
        expected = left[source] + 44 + 12 + outer + (outer - right[target])
        for t in range(first, first + 3):
            y = 6 * t
            if t != first:
                points.append((points[-1][0], y))
            if t == first:
                scan, end = range(source - 1, -1, -1), -11
            elif t == first + 1:
                scan, end = range(k), outer + 11
            else:
                scan, end = range(k - 1, target, -1), right[target]
            for j in scan:
                if t >= 2 * visit[j] + 1:
                    continue
                x, z = left[j] + y, right[j] - y
                if t % 2:
                    x, z = z, x
                bottom = y - depth[j]
                points.extend([(x, y), (x, bottom), (z, bottom), (z, y)])
                expected += 2 * depth[j]
                stats["dips"] += 1
            points.append((end, y))
        for lane in range(-2, 3):
            for index, p in enumerate(trace(points, lane)):
                assert p not in taken, (order, i, lane, p)
                taken.add(p)
                # No path may cut the central vertical of a pending visit.
                x, y = p
                assert x not in mid or y < 0 or mid[x] < y
                if index == 0:
                    assert p == (left[source], 6 * first - lane)
            assert p == (right[target], 6 * (first + 2) - lane)
            assert index == expected, (order, i, lane, index, expected)
            stats["lanes"] += 1
    stats["orders"] += 1
    stats["sites"] += len(taken)


if __name__ == "__main__":
    counts = Counter()
    for size in range(2, 7):
        for perm in permutations(range(size)):
            check(perm, counts)
    print(dict(counts))
