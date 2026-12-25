"""Compare both short bridges and the long branch with the Python generators."""
from collections import Counter
from itertools import product
from random import Random

from check_row_edits import cases, force, run, times
from check_row_joins import stretch
import bridge_tiles
import reset

ROUTES = {93: "bridge", 107: "before_pair"}


def main():
    rng = Random(93107)
    requests = set()
    forced = Counter()
    for key, word, table, price in cases():
        if key not in ROUTES:
            continue
        for keep in (times(word), stretch(word, rng), stretch(word, rng)):
            name = ROUTES[key]
            sites, marks, tags, dummy = force(word, table, price, name, keep)
            _, u, d, n = sites
            assert marks == [0, d, d+2] and not dummy and n == d+2
            t = keep[1]
            assert 3 <= t <= u-3 and t % 2 == 1 and u+2 <= d and d+1 in keep
            args = (3, t, u, d) if key == 93 else (3, t, u)
            assert tags[0] == (name, args)
            requests.add((key, t, u, d))
            forced[key] += 1
    assert set(forced) == ROUTES.keys()
    for t, gap, last in product((3, 5, 103), (3, 5, 107), (2, 4, 108)):
        u = t+gap
        requests.add((93, t, u, u+last))
        requests.add((107, t, u, u+2))
    rows = sorted(requests)
    samples = "".join(" ".join(map(str, row))+"\n" for row in rows)
    results = run("CheckTrackBridge", samples)
    stats = Counter()
    shapes = Counter()
    for (key, t, u, d), line in zip(rows, results, strict=True):
        numbers = iter(map(int, line.split()))
        pts = list(zip(numbers, numbers, numbers, strict=True))
        expected = bridge_tiles.bridge(t, u, d) if key == 93 else reset.before_pair(t, u)
        assert pts == [(x, y, -z) for x, y, z in expected]
        assert len(pts) == len(set(pts)) == d+3
        assert all(pts[v] == (i, i, 0) for i, v in enumerate([0, d, d+2]))
        assert all(x <= y and z <= 0 and 0 <= x+y < 4 for x, y, z in pts[:-1])
        def near(i, j):
            return sum(abs(x-y) for x, y in zip(pts[i], pts[j])) == 1
        assert all(near(i, i+1) for i in range(d+2))
        edges = {(0, t), (t, d), (u, d+1)}
        if d > u+2:
            edges.add((t, u))
        assert all(a+1 < b and near(a, b) for a, b in edges)
        shapes[key, d == u+2] += 1
        stats["contacts"] += len(edges)
        stats["positions"] += len(pts)
    assert len(shapes) == 3
    print("offers", forced.total(), dict(forced), "Lean drawings", len(rows), dict(stats))
    print("tag, short bridge", dict(shapes))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
