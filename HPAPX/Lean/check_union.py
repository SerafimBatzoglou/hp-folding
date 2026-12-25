"""Cross-check the actual edge lists and copy restrictions emitted by Lean."""
from collections import Counter
from itertools import product
import sys


def parse(lines):
    edges, local = [], {}
    for line in lines:
        op, *rest = line.split()
        nums = tuple(map(int, rest))
        if op == "edge":
            assert nums[0] == len(edges) and len(nums) == 7
            edges.append(nums[1:])
        elif op == "copy":
            i, j, n = nums
            assert (i, j) not in local
            local[i, j] = n, set()
        else:
            assert op == "triangle"
            local[i, j][1].add(nums)
    return edges, local


def triangles(edges):
    return {(c, a, b) for c, a, b in product(range(len(edges)), repeat=3)
            if edges[a][0] == edges[c][4] and edges[a][1] == edges[b][2]
            and edges[b][3] == edges[c][5]}


def check(edges, local):
    # At r=1 every component has target mass 4+1+2+3=10.
    expected = [(i, j) for i, n in enumerate((11, 6, 4)) for j in range(n)]
    assert len(edges) == 35 and list(local) == expected
    for start in (0, 2, 4):
        assert len(set(t[start:start+2] for t in edges)) == 35
    assert triangles(edges) == {(e, e, e) for e in range(35)}
    counts = Counter()
    seen = {}
    for a, b, c, d, e, f in edges:
        counts.update([("A", a), ("B", b), ("B", c), ("C", d), ("A", e), ("C", f)])
    assert max(counts.values()) == 6
    offset = 0
    for i, j in expected:
        n, found = local[i, j]
        subset = {(e, e, e) for e in range(i+1) if (offset+e) % 5 != 1}
        assert n == len(subset) and found == subset
        for row in edges[offset:offset+i+1]:
            for side, v in zip("ABBCAC", row):
                assert seen.setdefault((side, v), (i, j)) == (i, j)
        offset += i+1
    assert offset == 35
    assert sum(size for size, _ in local.values()) == 28
    # Merge one B name across two otherwise disjoint copies. This
    # violates degree accounting even though no new triangle appears.
    broken = edges.copy()
    a, _, _, d, e, f = broken[0]
    broken[0] = (a, edges[-1][1], edges[-1][2], d, e, f)
    assert triangles(broken) == triangles(edges)
    assert sum((b == edges[-1][1]) + (c == edges[-1][1])
               for _, b, c, _, _, _ in broken) > 6


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check(*parse(sys.stdin))
    print("Passed 21 copies, 35 edges per type, 42,875 candidate triples, 28 packed triangles")
