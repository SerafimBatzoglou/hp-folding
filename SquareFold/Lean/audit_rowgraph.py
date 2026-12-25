"""Test local optimization against unrestricted exhaustive enumeration.
Use the row sets of all rooted walks, and allow arbitrary recombination.
No crossing restriction at these small lengths.
"""

from audit_rowcode import walks
from audit_sweep import scan, walk, unit, price, check
from itertools import product
from collections import Counter


def linked(a, b):
    if any(v[0] != (u[0] or u[1]) for u, v in zip(a, b)):
        return False
    for i in range(len(a) - 1):
        for j, k in ((i, i + 1), (i + 1, i)):
            if a[j][1] and b[k][1] and a[j][2] != b[k][2]:
                return False
    return True


def direct(p, bits):
    return sum(
        bits[i] and bits[j] and unit(p[i], p[j])
        for i in range(len(bits))
        for j in range(i + 2, len(bits))
    )


def solve(layers, edges, bits):
    table = [(1, [a]) for a in layers[0]]
    for k, stage in enumerate(edges):
        future = []
        for b, sources in zip(layers[k + 1], stage):
            best = 0
            path = []
            for i in sources:
                prev, route = table[i]
                value = prev + price([layers[k][i], b], bits) if prev else 0
                if value > best:
                    path = route + [b]
                    best = value
            future.append((best, path))
        table = future
    ((value, rows),) = table
    assert check(rows)
    p = []
    for i in range(len(bits)):
        (pt,) = [(a[i][2], y) for y, a in enumerate(rows) if a[i][1]]
        p.append(pt)
    assert walk(p) and value == 1 + direct(p, bits)
    return value - 1


if __name__ == "__main__":
    assert __debug__
    stats = Counter()
    for n in range(8):
        allpaths = [p for p in walks([(0, 0)], n - 1) if len(p) == n] if n else [[]]
        layers = [set() for _ in range(2 * n + 2)]
        for p in allpaths:
            rows = scan([(x + n, y + n) for x, y in p], 2 * n)
            for layer, a in zip(layers, rows):
                layer.add(a)
        layers = list(map(sorted, layers))
        edges = [
            [[i for i, a in enumerate(prev) if linked(a, b)] for b in curr]
            for prev, curr in zip(layers, layers[1:])
        ]
        stats["transitions"] += sum(len(s) for stage in edges for s in stage)
        stats["walks"] += len(allpaths)
        for bits in product((False, True), repeat=n):
            optimum = max(direct(p, bits) for p in allpaths)
            value = solve(layers, edges, bits)
            assert optimum == value, (bits, optimum, value)
            stats["words"] += 1
    print(dict(stats))
