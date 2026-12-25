"""Rebuild every possible triangle from the endpoint IDs emitted by Lean."""
from collections import Counter, defaultdict
from pathlib import Path
from subprocess import check_output


def check():
    lines = check_output(["lake", "env", "lean", "-DautoImplicit=false",
                          "-DwarningAsError=true", "--run", "BatchCheck.lean"],
                         text=True, cwd=Path(__file__).resolve().parent).splitlines()
    rows = [tuple(-1 if x == "-" else int(x) for x in line.split()) for line in lines]
    sizes = range(2, 6)
    budget = 4 + sum(sizes)
    blocks = [(i, j) for i, s in enumerate(sizes) for j in range(budget//s+1)]
    assert [r[:3] for r in rows] == [(i, j, k) for i, j in blocks for k in range(sizes[i])]
    names = Counter(v for r in rows for v in r[3:9])
    assert set(names) == set(range(3*len(rows))) and set(names.values()) == {2}
    used_left, used_right = set(), set()
    losses = defaultdict(int)
    for x, row in enumerate(rows):
        i, j, k, _, _, _, _, a, c, left, right, l, r = row
        matches = [(u, v) for u, p in enumerate(rows) if p[3] == a
                   for v, q in enumerate(rows) if p[4] == q[5] and q[6] == c]
        assert len(matches) == 1
        u, v = matches[0]
        assert rows[u][:2] == rows[v][:2] == (i, j)
        if (i+j+k) % 3 == 0:
            assert left == right == l == r == -1
            losses[i, j] += 1
        else:
            assert (u, v) == (left, right)
            assert (rows[u][2], rows[v][2]) == (l, r)
            assert l == (k+1) % sizes[i] and r == sizes[i]-1-k
            assert u not in used_left and v not in used_right
            used_left.add(u)
            used_right.add(v)
    assert sum(losses.values()) == len(rows) - len(used_left)
    # Reusing a block's names would introduce a triangle across copies.
    assert rows[0][7] != rows[2][7] and rows[0][2] == rows[2][2]
    print(len(blocks), "copies,", len(names), "names,", len(rows), "triangles,",
          len(used_left), "selected,", sum(losses.values()), "missing")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check()
