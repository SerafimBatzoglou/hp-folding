"""Cross-check emitted tests, equality edges and candidate decoding."""
from itertools import combinations, product
import sys


def decode(b):
    return b.find("1") if "1" in b else 0


def flag(x):
    return str(x).lower()


rows = iter(sys.stdin)
for mask in range(256):
    b = f"{mask:08b}"[::-1]
    x, y = map(int, b[:2])
    a, c = 2 + decode(b[2:5]), 2 + decode(b[5:8])
    ok = [(x+2*c+3*a) % 3 == 0, (a+2*y+3*a) % 3 == 1]
    assert next(rows).split() == ["test", str(mask), *map(flag, ok)]

variables = [0, 1, 0, 2, 1, 3, 0, 2, 1, 0, 1, 0]
fibers = [[i for i, u in enumerate(variables) if u == v] for v in range(5)]
edges = []
for j in range(48):
    kind, label, src, dst = next(rows).split()
    assert kind == "edge" and int(label) == j
    a, b = int(src), int(dst)
    assert a == j // 4
    group = fibers[variables[a]]
    assert b == group[(group.index(a) + 1 + j % 4) % len(group)]
    edges.append((a, b))
for i in range(12):
    assert sum(i in e for e in edges) <= 8
cuts = 0
for group in fibers:
    for size in range(len(group)//2+1):
        for subset in combinations(group, size):
            assert sum((a in subset) != (b in subset) for a, b in edges) >= size
            cuts += 1

words = set()
for mask in range(2048):
    b = f"{mask:011b}"[::-1]
    word = b[:decode(b[5:])]
    assert next(rows).split() == ["word", str(mask), "w"+word]
    words.add(word)
assert next(rows, None) is None
assert words == {"".join(p) for n in range(6) for p in product("01", repeat=n)}
print(f"256 mixed assignments, 48 edges, {cuts} small cuts, 2048 bit patterns, {len(words)} words")
