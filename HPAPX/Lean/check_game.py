"""Check the emitted test rows, truth table and decoder by separate enumeration."""
import sys
from itertools import product

rows = iter(sys.stdin)
for k in range(1024):
    a, b, t, c, d, r, u, v, x, y = [(k >> j) & 1 for j in range(10)]
    passed = (a ^ b == t and d ^ c == a * b and r != c and u ^ c == x and v ^ c == y)
    assert next(rows).split() == ["J", str(k), str(passed).lower()]
for k in range(16):
    # The two evaluation tables are 1010 and 1100. A tie selects zero.
    choice = min(range(2), key=lambda j: (k ^ (10, 12)[j]).bit_count())
    assert next(rows).split() == ["D", str(k), str(choice)]

count = 0
for e, a, b, c, p in product(range(2), range(16), range(16), range(16), range(4)):
    # Split the pair address into left and right coordinates independently.
    first = sum(((p >> (i // 2)) & 1) << i for i in range(4))
    last = sum(((p >> (i % 2)) & 1) << i for i in range(4))
    relation = 2 if e == 0 else 0
    edge = (a, b, a ^ b, c, c ^ (a & b), c ^ relation, c ^ first, c ^ last)
    expected = [8 + 16*e + i for i in edge] + [4*e+p, 4+p]
    tag, *actual = next(rows).split()
    assert tag == "A" and list(map(int, actual)) == expected, (count, actual, expected)
    count += 1
assert next(rows, None) is None
print(f"{count} rows, {10*count} addresses, 1024 predicate inputs, 16 decoder inputs")
