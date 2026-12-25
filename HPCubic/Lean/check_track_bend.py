"""Compare every lattice position of the eight bend rules with Python."""
from collections import Counter, defaultdict
from random import Random

from check_row_edits import cases, force, run, times
from check_row_joins import stretch
import cyclic


def main():
    rng = Random(126133)
    expected = {}
    contacts = defaultdict(set)
    forced = Counter()
    shapes = Counter()
    for key, word, table, price in cases():
        if key not in range(126, 134):
            continue
        name = "entry" if key >= 132 else "bend"
        for keep in (times(word), stretch(word, rng), stretch(word, rng)):
            sites, marks, tags, dummy = force(word, table, price, name, keep)
            _, u, d, n = sites
            assert marks == [0, d, n] and not dummy
            c, w = keep[keep.index(u)+1:keep.index(u)+3]
            assert u+3 <= c <= d-3
            edges = {(u, c)}
            if key in (126, 127, 132, 133):
                w = x = 0
                edges.update({(0, d-1), (u, d-1)})
                if key >= 132:
                    edges.add((1, u))
                shapes["one"] += 1
            else:
                assert c+2 <= w <= d-3
                elbow = word[0] in (2, 3, 5, 13, 15)
                x = keep[1+int(word[0] in (5, 15))]-1 if elbow else 2
                edges.add((u, w))
                if key <= 129:
                    assert elbow
                    edges.add((x+1, u))
                shapes["short" if u == 2 else "elbow" if elbow else "default"] += 1
            if key % 2:
                edges.add((d, n-1))
            assert len(edges) == (3, 3, 2, 4)[(key-126)//2] + key % 2
            assert all(a in keep and b in keep and a+1 < b for a, b in edges)
            args = x, u, c, w, d, n
            _, path = cyclic.track([-2, *marks, n+2], "slabs", tags, 0, 0)
            pts = [(a-1, b-1, z) for a, b, z in path[2:-2]]
            assert expected.setdefault(args, pts) == pts
            contacts[args].update(edges)
            forced[key] += 1
    assert set(forced) == set(range(126, 134)) and len(shapes) == 4
    samples = "".join(" ".join(map(str, row))+"\n" for row in expected)
    results = run("CheckTrackBend", samples)
    stats = Counter()
    for (args, path), line in zip(expected.items(), results, strict=True):
        *_, d, n = args
        numbers = iter(map(int, line.split()))
        pts = list(zip(numbers, numbers, numbers, strict=True))
        assert pts == path, args
        assert len(pts) == len(set(pts)) == n+1
        assert all(pts[j] == (i, i, 0) for i, j in enumerate((0, d, n)))
        assert all(x <= y and z <= 0 and 0 <= x+y < 4 for x, y, z in pts[:-1])
        assert all(x <= 0 for x, _, _ in pts[:d])
        assert all(x == 1 and y in (1, 2) for x, y, _ in pts[d:n])
        assert min(z for _, _, z in pts[d:]) == 1-(n-d)//2
        def near(i, j):
            return sum(abs(a-b) for a, b in zip(pts[i], pts[j])) == 1
        assert all(near(i, i+1) for i in range(n))
        assert all(near(a, b) for a, b in contacts[args])
        stats["contacts"] += len(contacts[args])
        stats["positions"] += len(pts)
    print("offers", forced.total(), dict(forced), "shapes", dict(shapes))
    print("Lean drawings", len(expected), dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
