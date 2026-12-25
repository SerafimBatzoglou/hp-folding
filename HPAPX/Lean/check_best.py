"""Compare Lean's ordered candidate selection with direct, stable optimization."""
from itertools import product
import sys


def value(x):
    return int(x[::-1] or "0", 2)


stream = iter(sys.stdin)
small = sorted(("".join(w) for n in range(7) for w in product("01", repeat=n)),
               key=lambda x: (len(x), value(x)))
count = 0
for x in small:
    tag, word, flags, *positions = next(stream).split()
    assert (tag, word) == ("W", "b" + x)
    assert flags == "".join(str(int(value(x) <= value(y))) for y in small)
    assert positions == ["b1"+b for b in x] + ["b0", "b0"]
    count += len(positions)

alphabet = ["", "011", "1", "11", "1100", "101"]
seed = "110"
total = entries = 0
for n in range(5):
    for j in range(6**n):
        tag, length, index, low, high, *positions = next(stream).split()
        assert tag == "S" and (int(length), int(index)) == (n, j)
        xs = [alphabet[(j//6**i) % 6] for i in range(n)]
        assert positions == ["b1"+x for x in xs] + ["b0", "b0"]
        # Python breaks ties by first occurrence. The seed has lowest priority.
        eligible = [x for x in xs + [seed] if x.startswith("1")]
        for op, out in ((min, low), (max, high)):
            assert out == "b" + op(eligible, key=lambda x: value(x[1:]))
            total += 1
        entries += len(positions)
assert next(stream, None) is None
print(f"Matched {len(small)**2} comparisons, {total} selections, "
      f"{count} letter and {entries} candidate queries")
