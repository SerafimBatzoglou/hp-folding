"""Decode the 256 pairs of 4-bit tables and independently score all walks."""
from itertools import product
import sys

stream = iter(sys.stdin)
choices = checked = accepted = 0
for a, b in product(range(16), repeat=2):
    aa, bb, x, y, log = next(stream).split()
    assert (a, b) == (int(aa), int(bb))
    tables = (a, b)

    def predict(vertex, step=None):
        # Empty path uses the default port. Bit 1 is deliberately never read.
        pos = 0 if step is None else 2+step
        return (tables[vertex] >> pos) & 1

    for v, decoded in enumerate((x, y)):
        count = 2*predict(v) + predict(0, v) + predict(1, v)
        assert int(decoded) == int(count > 2)
        choices += 1

    expected = ""
    for v in range(2):
        for tape in range(8):
            path = [v] + [(tape >> i) & 1 for i in range(3)]
            for length in range(1, 4):
                end = path[length]
                ok = True
                for k in range(length):
                    if k > 1 or length-1-k > 1:
                        continue
                    left = predict(v, path[1] if k else None)
                    right = predict(end, path[length-1] if length-1-k else None)
                    ok &= (left, right) == (path[k], path[k+1])
                expected += str(int(ok))
                accepted += ok
                checked += 1
    assert expected == log, (a, b, expected, log)
assert next(stream, None) is None
print(f"{checked} tests, {accepted} accepts, {choices} plurality decodings")
