"""Compare all three Lean edge arrays to graphs glued from direct adjacency."""
from collections import Counter, defaultdict
from pathlib import Path
from subprocess import check_output
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "HPAPX"))
from source_checks import base, edges, triangles


def check(lines, n, blocks):
    g = len(blocks)*315 + 6*n
    rows = [tuple(map(int, next(lines).split())) for _ in range(g)]
    actual = set()
    adjacency = defaultdict(set)
    degree = Counter()

    def color(v):
        x, y = divmod(v // (len(blocks)+n), 18)
        return (x+2*y) % 3

    for a, b, c, d, e, f in rows:
        assert (color(a), color(b), color(c), color(d), color(e), color(f)) == (0,1,1,2,0,2)
        for v, u in [(a, b), (c, d), (e, f)]:
            edge = frozenset((v, u))
            assert edge not in actual
            actual.add(edge)
            adjacency[v].add(u)
            adjacency[u].add(v)
            degree.update(edge)
    assert max(degree.values()) <= 36
    raw, holes = base()
    raw_edges, raw_tri = edges(raw), triangles(raw)
    expected, owners = set(), set()
    for i, triple in enumerate(blocks):
        ids = {p: i for p in raw}
        for part, hole in enumerate(holes):
            ids.update((p, len(blocks)+triple[part]) for p in hole)
        labels = {p: (18*p[0]+p[1])*(len(blocks)+n) + ids[p] for p in raw}
        expected.update(frozenset(labels[p] for p in e) for e in raw_edges)
        for tri in raw_tri:
            image = frozenset(labels[p] for p in tri)
            assert image not in owners
            owners.add(image)
    assert actual == expected
    assert triangles(adjacency) == owners
    return len(actual), len(owners), max(degree.values())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    lines = iter(check_output(["lake", "env", "lean", "-DautoImplicit=false",
                               "-DwarningAsError=true", "--run", "TorusCheck.lean"],
                              cwd=Path(__file__).resolve().parent, text=True).splitlines())
    cases = [(1, [(0, 0, 0)]*6),
             (2, [tuple((i >> d) & 1 for d in range(3)) for i in range(8)]),
             (5, [(i, (i+j)%5, (i+2*j)%5) for i in range(5) for j in range(5)])]
    for n, blocks in cases:
        print(n, len(blocks), check(lines, n, blocks))
    assert next(lines, None) is None
