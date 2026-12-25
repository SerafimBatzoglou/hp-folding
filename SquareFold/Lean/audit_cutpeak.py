"""Unit-run checks for monotone tiles, rotated caps, and long chains of shares."""

from itertools import product
from collections import Counter
from audit_cutplan import extend, arch, arm


def hook(right, r):
    x, y = right[-1]
    extend(right, x + r // 2 - 1, y)
    extend(right, x + r // 2 - 1, y + 1)
    extend(right, x - 1, y + 1)


def share(left, right):
    x, y = left[-1]
    extend(left, x - 1, y)
    extend(left, x - 1, y + 1)
    extend(right, x, y + 2)
    extend(right, x - 1, y + 2)


def pivot(left, right, t, h, w):
    x, y = left[-1]
    extend(left, x - t, y)
    extend(left, x - t, y + 1)
    extend(left, x - 1, y + 1)
    extend(left, x - 1, y + h)
    lengths = [0] * (h - 1)
    if h >= 3:
        lengths[1] = w
    arm(right, 1, lengths)


def check(drawing):
    assert len(drawing) == len(set(drawing))
    peak = max(range(len(drawing)), key=lambda i: drawing[i][1])
    counts = Counter()
    for i, ((x, y), (u, v)) in enumerate(zip(drawing, drawing[1:])):
        assert abs(x - u) + abs(y - v) == 1
        assert y <= v if i < peak else v <= y
        if y != v:
            counts[max(y, v)] += 1
    assert max(counts.values(), default=0) <= 2


def test():
    count = steps = 0
    for r, depth, t, h, w, k in product(
        (2, 4, 18, 200), (0, 1, 2, 31), (1, 3, 21), (2, 3, 4, 5), (0, 1, 18), (0, 1, 20)
    ):
        left, right = [(0, 0)], [(1, 0)]
        hook(right, r)
        for _ in range(depth):
            share(left, right)
        x, y = left[-1]
        end = [(x, y)]
        extend(end, x - k, y)
        extend(end, x - k, y + 1)
        extend(end, x, y + 1)
        vertical = left[:-1] + end + right[-2::-1]
        pivot(left, right, t, h, w)
        x, y = left[-1]
        top = left[:-1] + arch(x, y, 1, k) + right[-2::-1]
        for path in (vertical, top):
            for q in (path, [(1 - x, y) for x, y in reversed(path)]):
                check(q)
                count += 1
                steps += len(q) - 1
    print(count, "drawings,", steps, "unit steps")


if __name__ == "__main__":
    test()
