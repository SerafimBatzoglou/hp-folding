"""Falsify row rules with small exhaustions independent of the Lean proofs."""

from itertools import product
from collections import Counter


# Each cell is (below, here, x). Every absent column is arbitrary.
def check(rows, skip=None):
    n = len(rows[0])
    labels = range(n)
    edges = [(i, j) for i in labels for j in labels if abs(i - j) == 1]
    if skip != "start" and any(b or h for b, h, x in rows[0]):
        return False
    if skip != "finish" and any(not b for b, h, x in rows[-1]):
        return False
    for a in rows:
        if skip != "disjoint" and any(b and h for b, h, x in a):
            return False
        columns = [x for b, h, x in a if h]
        if skip != "unique" and len(columns) != len(set(columns)):
            return False
        for i, j in edges:
            if skip != "gap" and a[i][0] and not (a[j][0] or a[j][1]):
                return False
            if skip != "step" and a[i][1] and a[j][1] and abs(a[i][2] - a[j][2]) != 1:
                return False
    for a, b in zip(rows, rows[1:]):
        if skip != "next" and any(b[i][0] != (a[i][0] or a[i][1]) for i in labels):
            return False
        for i, j in edges:
            if skip != "align" and a[i][1] and b[j][1] and a[i][2] != b[j][2]:
                return False
    return True


def scan(p, height):
    return [
        tuple((k < y, k == y, x if y == k else 73) for x, k in p)
        for y in range(height + 2)
    ]


def unit(a, b):
    return sum(abs(x - y) for x, y in zip(a, b)) == 1


def walk(p):
    return len(set(p)) == len(p) and all(unit(a, b) for a, b in zip(p, p[1:]))


def price(rows, bits):
    c = 0
    for a, b in zip(rows, rows[1:]):
        for i in range(len(a)):
            for j in range(i + 2, len(a)):
                if bits[i] and bits[j]:
                    c += int(
                        (a[i][1] and a[j][1] and abs(a[i][2] - a[j][2]) == 1)
                        or (a[i][1] and b[j][1] and a[i][2] == b[j][2])
                        or (a[j][1] and b[i][1] and a[j][2] == b[i][2])
                    )
    return c


if __name__ == "__main__":
    assert __debug__
    stats = Counter()
    cells = list(product([False, True], repeat=3))
    for n in range(4):
        end = [(True, False, 41)] * n
        start = [(False, False, 17)] * n
        for raw in product(cells, repeat=2 * n):
            rows = [start, raw[:n], raw[n:], end]
            stats["cell sequences"] += 1
            if not check(rows):
                continue
            stats["accepted"] += 1
            p = []
            for i in range(n):
                (pos,) = [(a[i][2], y) for y, a in enumerate(rows) if a[i][1]]
                assert all(a[i][0] == (pos[1] < y) for y, a in enumerate(rows))
                p.append(pos)
            assert walk(p)
    for n in range(6):
        for p in product(list(product(range(3), range(1, 4))), repeat=n):
            rows = scan(p, 3)
            ok = walk(p)
            stats["labeled placements"] += 1
            assert check(rows) == ok, p
            if not ok:
                continue
            for bits in product([False, True], repeat=n):
                direct = sum(
                    bits[i] and bits[j] and unit(p[i], p[j])
                    for i in range(n)
                    for j in range(i + 2, n)
                )
                assert price(rows, bits) == direct
                stats["scores"] += 1
    a, b, h, t = (False, False, 0), (True, False, 0), (False, True, 0), (True, True, 0)
    cases = {
        "start": [[h], [b]],
        "finish": [[a], [a]],
        "disjoint": [[a], [h], [t], [b]],
        "next": [[a], [b]],
        "unique": scan([(0, 1), (0, 2), (0, 1)], 2),
        "gap": scan([(0, 1), (0, 3)], 3),
        "step": scan([(0, 1), (2, 1)], 1),
        "align": scan([(0, 1), (1, 2)], 2),
    }
    for mutation, rows in cases.items():
        assert not check(rows) and check(rows, mutation), mutation
        stats["necessary checks"] += 1
    print(dict(stats))
