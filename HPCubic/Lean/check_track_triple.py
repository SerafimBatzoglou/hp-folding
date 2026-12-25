"""Compare all nine final Lean rules with forced original Python paths."""
from collections import Counter
from random import Random

from check_row_edits import cases, force, run, times
from check_row_joins import stretch
import cyclic

ROUTES = {7: "across", 8: "spaced", 118: "twice", 119: "twice", 134: "short",
          135: "short", 138: "trio", 139: "trio", 143: "across"}


def main():
    rng = Random(199500)
    forced, shapes, stats = Counter(), Counter(), Counter()
    expected = {}
    for key, word, table, price in cases():
        if key not in ROUTES:
            continue
        name = ROUTES[key]
        for keep in (times(word), *(stretch(word, rng) for _ in range(8))):
            sites, marks, tags, dummy = force(word, table, price, name, keep)
            _, u, v, d, n = sites
            pin = u if name in ("across", "short") else v
            assert marks == [0, pin, d, n] and not dummy
            a = keep[1]
            b = keep[keep.index(u)+1] if name == "trio" else keep[2]
            c = keep[keep.index(v)+1+int(name == "twice")]
            shape = (name,)
            if name == "twice":
                shape += (d == c+3,)
                pairs = [(0, 3), (2, 5), (2, c)]
            elif name == "short":
                shape += (d == c+3,)
                pairs = [(1, 4), (4, c)]
            elif name == "across":
                shape += (key == 143,)
                pairs = [(a, v), (v, c)] + ([(0, u+1)] if key == 143 else [])
            elif name == "trio":
                shape += (v == b+3, d == c+3)
                pairs = [(a, u), (u, b), (u, c)]
            else:
                shape += (c == v+3,)
                pairs = [(a, u), (b, u), (u, c)]
            if key in (119, 135, 139):
                pairs.append((d, n-1))
            assert len(pairs) == len(set(pairs))
            assert all(i+1 < j and i in keep and j in keep for i, j in pairs)
            _, path = cyclic.track([-2, *marks, n+2], "slabs", tags, 0, 0)
            pts = [(x-1, y-1, z) for x, y, z in path[2:-2]]
            args = key, a, b, u, v, c, d, n
            spec = pts, pairs, marks
            assert expected.setdefault(args, spec) == spec
            forced[key] += 1
            shapes[shape] += 1
    assert set(forced) == ROUTES.keys() and len(shapes) == 12
    samples = "".join(" ".join(map(str, row))+"\n" for row in expected)
    results = run("CheckTrackTriple", samples)
    for (args, (path, pairs, marks)), line in zip(expected.items(), results, strict=True):
        n = args[-1]
        numbers = iter(map(int, line.split()))
        pts = list(zip(numbers, numbers, numbers, strict=True))
        assert pts == path, args
        assert len(pts) == len(set(pts)) == n+1
        assert all(pts[j] == (i, i, 0) for i, j in enumerate(marks))
        assert all(x <= y and z <= 0 and 0 <= x+y < 6 for x, y, z in pts[:-1])
        def near(i, j):
            return sum(abs(a-b) for a, b in zip(pts[i], pts[j])) == 1
        assert all(near(i, i+1) for i in range(n))
        assert all(near(i, j) for i, j in pairs)
        stats["contacts"] += len(pairs)
        stats["positions"] += len(pts)
    print("offers", forced.total(), dict(forced), "shapes", dict(shapes))
    print("Lean drawings", len(expected), dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
