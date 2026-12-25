"""Replay the finite tape operations on a sparse doubly infinite tape."""
from itertools import product
import sys

words = {"".join(p) for n in range(4) for p in product("_01", repeat=n) if not p or p[-1] != "_"}
pending = set(product(words, repeat=2))
stream = iter(sys.stdin)
checks = 0
while pending:
    for op in "LR_01":
        tokens = next(stream).split()
        assert len(tokens) == 4 and all(t.startswith("s") for t in tokens)
        l, r, left, right = (t[1:] for t in tokens)
        if op == "L":
            key = l, r
            pending.remove(key)
        assert (l, r) == key
        cells = {i-len(l): v for i, v in enumerate(l[::-1]+r) if v != "_"}
        head = {"L": -1, "R": 1}.get(op, 0)
        if op == "_":
            cells.pop(0, None)
        elif op in "01":
            cells[0] = op
        read = lambda delta: cells.get(head+delta, "_")
        assert "".join(read(-i-1) for i in range(5)).rstrip("_") == left
        assert "".join(read(i) for i in range(5)).rstrip("_") == right
        checks += 1
assert next(stream, None) is None
print(f"Matched {checks} tape operations from {len(words)**2} configurations")
