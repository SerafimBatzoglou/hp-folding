"""Independently reconstruct each compiled row and its projection."""
from itertools import product
import sys


def gate(m, x, y):
    return m >> (x + 2*y) & 1


def first(a, kind, x, y):
    return (gate(a, x, y), gate(a, y, y), gate(a, y, x))[kind]


def second(b, kind, u, x, y):
    return (gate(b, u, y), gate(b, u, u), gate(b, u, x))[kind]


pending = set(product(range(16), range(16), range(3)))
satisfying = 0
for line in sys.stdin:
    a, b, kind, table, *rows = line.split()
    a, b, kind = map(int, (a, b, kind))
    pending.remove((a, b, kind))
    assert len(table) == 4 and len(rows) == 16
    projected = [0]*4
    for m, record in enumerate(rows):
        v, u, x, y = [m >> j & 1 for j in range(4)]
        errors = ((first(a, kind, x, y) != u) + (second(b, kind, u, x, y) != v)
                  + int((u if kind == 2 else v) != 1))
        assert record == f"{x}{y}{errors}"
        if errors == 0:
            projected[x+2*y] += 1
            satisfying += 1
    for m in range(4):
        x, y = m & 1, m >> 1
        u = first(a, kind, x, y)
        v = second(b, kind, u, x, y)
        assert projected[m] == int(table[m]) == (u if kind == 2 else v)
assert not pending
print(f"768 two-gate circuits, 12288 assignments, {satisfying} satisfying extensions")
