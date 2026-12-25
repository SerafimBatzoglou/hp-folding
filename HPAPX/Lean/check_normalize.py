"""Independent check for explicit row routing and normalization.

This two-port cycle is for testing the mechanics, not the fixed expander.
"""
from itertools import product
import sys

rows = ((0, 0, 1), (1, 0, 1), (1, 1, 0))
stream = iter(sys.stdin)
fibers = [[(v, i) for v, i in product(range(3), repeat=2) if rows[v][i] == x]
          for x in range(3)]


def test(v, t):
    return (t[0] == t[1], t[0] != t[1], t[1] == t[2])[v]


def triple(mask):
    return [(mask >> i) & 1 for i in range(3)]


def passes(v, i, j, left, right):
    return v == 3 or test(v, left) and left[i] == right[j]


for v, i, a, b in product(range(4), range(3), range(2), (False, True)):
    if v == 3:
        w, j, d = v, i, a
    else:
        fiber = fibers[rows[v][i]]
        step = 1 if b else -1
        w, j = fiber[(fiber.index((v, i))+step) % len(fiber)]
        d = 1-a
    prefix = f"P {v} {str(b).lower()} {i} {a} {w} {str(not b).lower()} {j} {d} "
    bits = ""
    for u, z in product(range(8), repeat=2):
        ok = (passes(v, i, j, triple(u), triple(z)) if b
              else passes(w, j, i, triple(z), triple(u)))
        bits += str(int(ok))
    assert next(stream).strip() == prefix+bits, prefix

for v, i, j in product(range(4), repeat=3):
    assert next(stream).strip() == f"M {v} {i} {j} {(v+i-j)%4} {j} {i}"

for mask in range(512):
    labels = [triple(mask >> (3*v)) for v in range(3)]
    chosen = [int(2*sum(labels[v][i] for v, i in f) >= len(f)) for f in fibers]
    errors = sum(not test(v, [chosen[j] for j in row]) for v, row in enumerate(rows))
    assert next(stream).split() == ["R", str(mask), *map(str, chosen), str(errors)]
assert next(stream, None) is None
print("48 directed ports, 3072 predicate evaluations, 64 mixing steps, 512 rounded assignments")
