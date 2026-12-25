"""Check the finite inequalities deduced from the layers.cpp output."""
from pathlib import Path
from sys import argv

if not __debug__:
    raise RuntimeError("enable assertions")

path = Path(argv[1]) if len(argv) == 2 else Path(__file__).with_name("layers.txt")
rows = [line.split() for line in path.read_text().splitlines()]
assert len(rows) == 90
for n, row in enumerate(rows, 1):
    j, size, failed, lower = map(int, row[:4])
    assert j == n == len(row[4])
    assert size > 0 and 0 <= failed <= size and (not failed) == (lower >= 7)
    if n <= 18:
        continue  # SHORT.md
    # Worst possible loss 2 OPT - 3 S accounting for T9 and the
    # layer bound, for each possible integer OPT from 0 to 2N+3.
    loss = max(min(2 * opt - 3 * ((5 * opt + 7) // 8), 7 - lower)
               for opt in range(2 * n + 4))
    assert loss <= 9
    if n >= 44:
        assert loss <= 6
    if n >= 62:
        assert loss <= 3
    if n >= 75:
        assert loss <= 1
    if n >= 82 or n == 80:
        assert loss <= 0
print("Verified the finite implications through N = 90")
