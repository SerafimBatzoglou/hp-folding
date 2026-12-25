"""Compare the emitted scaled quotient with direct exact arithmetic."""
from itertools import product
import sys

cases = set(product((1, 2, 5, 13), (1, 3, 4, 11), (0, 1),
                    [*range(256), 2**128+17, 2**129-1, 2**256+2**129+1]))
total = len(cases)
zeros = ends = wide = 0
for line in sys.stdin:
    m, d, c, a, state = line.split()
    m, d, c, a = map(int, (m, d, c, a))
    cases.remove((m, d, c, a))
    q = max(0, m*a-c)//d
    r = m*a-d*q
    assert 0 <= r <= d
    binary = format(q, "b")[::-1] if q else ""
    assert state == "".join("1"+b for b in binary) + "0" + "1"*r
    zeros += int(a == 0)
    ends += int(r == d)
    wide += int(a >= 2**128)
assert not cases and zeros and ends and wide
print(f"Checked {total} scaled outputs, {zeros} zero scores, {ends} full remainders, "
      f"{wide} scores of at least 129 bits")
