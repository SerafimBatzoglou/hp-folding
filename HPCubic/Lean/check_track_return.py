"""Cross-check return_corner including both possibly absent arches."""
from collections import Counter, defaultdict
from itertools import product
from random import Random

from check_row_edits import cases, force, run, times
from check_row_joins import stretch
import tiles

ROUTES = {116: "revisit", 117: "revisit_end", 124: "return", 125: "closed"}


def mandatory(u, d):
    return {(0, d+1), (u, d+1)}


def main():
    rng = Random(116117)
    requests = defaultdict(set)
    forced = Counter()
    fees = {}
    for line in run("CheckRowEdits"):
        _, tag, _, bonus, *_ = line.split()
        fees[int(tag)] = int(bonus)
    for key, word, table, price in cases():
        if key not in ROUTES:
            continue
        for keep in (times(word), stretch(word, rng), stretch(word, rng)):
            name = ROUTES[key]
            sites, marks, tags, dummy = force(word, table, price, name, keep)
            _, u, d, n = sites
            assert marks == [0, d, n] and not dummy and tags[0] == (name, u)
            assert 2 <= u <= d-2 and d+4 <= n and d+1 in keep
            edges = mandatory(u, d)
            if key in (116, 117):
                edges.add((u, d-1))
            if key in (117, 125):
                edges.add((d, n-1))
            assert len(edges) == fees[key]
            assert all(a in keep and b in keep and a+1 < b for a, b in edges)
            requests[u, d, n].update(edges)
            forced[key] += 1
    assert set(forced) == ROUTES.keys()
    for u, second, last in product((2, 4, 6, 100), (2, 4, 8, 102), (4, 6, 12, 104)):
        d = u+second
        n = d+last
        row = requests[u, d, n]
        row.update(mandatory(u, d))
        row.add((d, n-1))
        if second >= 4:
            row.add((u, d-1))
    samples = "".join(" ".join(map(str, row))+"\n" for row in requests)
    results = run("CheckTrackReturn", samples)
    stats = Counter()
    shapes = Counter()
    for ((u, d, n), edges), line in zip(requests.items(), results, strict=True):
        numbers = iter(map(int, line.split()))
        pts = list(zip(numbers, numbers, numbers, strict=True))
        expected = list(tiles.return_corner(0, u, d, n-d))
        assert pts == [(x, y, -z) for x, y, z in expected], (u, d, n)
        assert len(pts) == len(set(pts)) == n+1
        assert all(pts[v] == (i, i, 0) for i, v in enumerate([0, d, n]))
        assert all(x <= y and z <= 0 and 0 <= x+y < 4 for x, y, z in pts[:-1])
        def near(i, j):
            return sum(abs(x-y) for x, y in zip(pts[i], pts[j])) == 1
        assert all(near(i, i+1) for i in range(n))
        assert all(a+1 < b and near(a, b) for a, b in edges)
        shapes[d-u > 2, n-d > 4] += 1
        stats["contacts"] += len(edges)
        stats["positions"] += len(pts)
    assert len(shapes) == 4
    print("offers", forced.total(), dict(forced), "Lean drawings", len(requests), dict(stats))
    print("optional arch use", dict(shapes))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
