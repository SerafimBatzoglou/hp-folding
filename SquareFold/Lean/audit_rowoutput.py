"""Independent audit of site extraction and direction encoding."""

from audit_rowcode import walks
from audit_sweep import scan, check


def extract(rows, i):
    y = sum(h for h, a in enumerate(rows) if a[i][1])
    return rows[y][i][2], y


def code(a, b):
    if b[0] != a[0]:
        return [0, 0, int(b[0] != a[0] + 1)]
    if b[1] != a[1]:
        return [0, 1, int(b[1] != a[1] + 1)]
    return [1, 0, 1]


def decode(length, stream):
    assert len(stream) == 3 * max(length - 1, 0)
    p = [(0, 0)] if length else []
    for i in range(0, len(stream), 3):
        tag = 4 * stream[i] + 2 * stream[i + 1] + stream[i + 2]
        step = [(1, 0), (-1, 0), (0, 1), (0, -1)][tag]
        p.append(tuple(u + v for u, v in zip(p[-1], step)))
    return p


def audit(p):
    n = len(p)
    rows = scan([(a + n, b + n) for a, b in p], 2 * n)
    assert check(rows)
    points = [extract(rows, i) for i in range(n)]
    stream = [b for u, v in zip(points, points[1:]) for b in code(u, v)]
    assert decode(n, stream) == p
    return len(stream)


if __name__ == "__main__":
    assert __debug__
    bits = audit([])
    count = 1
    for p in walks([(0, 0)], 9):
        count += 1
        bits += audit(p)
    print(count, "walks", bits, "direction bits")
