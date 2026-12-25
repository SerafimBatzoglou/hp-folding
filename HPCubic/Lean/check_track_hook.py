"""Replay the two entrances sharing a reversed ground hook."""
from collections import Counter, defaultdict
from itertools import product
from random import Random

from check_row_edits import cases, force, run, times
from check_row_joins import stretch
import bridge_tiles
import reset

ROUTES = {90: "higher", 91: "higher", **dict.fromkeys(range(112, 116), "hook")}


def main():
    rng = Random(112115)
    requests = defaultdict(set)
    forced = Counter()
    fees = {}
    for line in run("CheckRowEdits"):
        _, tag, _, bonus, *_ = line.split()
        fees[int(tag)] = int(bonus)
    for key, word, table, price in cases():
        if key not in ROUTES:
            continue
        high = int(key < 100)
        for keep in (times(word), stretch(word, rng), stretch(word, rng)):
            name = ROUTES[key]
            sites, marks, tags, dummy = force(word, table, price, name, keep)
            _, u, d, n = sites
            assert marks == [0, d, n] and not dummy
            i = 1-high
            t = keep[keep.index(sites[i])+1+int(word[i] in (5, 15))]
            assert sites[i]+3 <= t <= sites[i+1]-3 and t % 2 == 1
            assert d+4 <= n and d+1 in keep
            args = (t, u, d, n) if high else (u, t, d, n)
            assert tags[0] == (name, (fees[key], *args))
            edges = {(0, d+1), (u, d+1), (t, u) if high else (u, t)}
            if key in (114, 115):
                edges.add((u, d-1))
            if key in (90, 113, 115):
                edges.add((d, n-1))
            assert len(edges) == fees[key]
            assert all(a in keep and b in keep and a+1 < b for a, b in edges)
            requests[high, u, t, d, n].update(edges)
            forced[key] += 1
    assert set(forced) == ROUTES.keys()
    for high, a, b, c, last in product((0, 1), (0, 4, 100), (0, 2, 102),
                                        (0, 4, 104), (4, 6, 8, 106)):
        if high:
            t, u, d = 3+a, 6+a+b, 8+a+b+c
        else:
            u, t, d = 2+a, 5+a+b, 8+a+b+c
        n = d+last
        req = requests[high, u, t, d, n]
        req.update({(0, d+1), (u, d+1), (d, n-1), (t, u) if high else (u, t)})
        if not high:
            req.add((u, d-1))
    samples = "".join(" ".join(map(str, row))+"\n" for row in requests)
    results = run("CheckTrackHook", samples)
    stats = Counter()
    shapes = Counter()
    for ((high, u, t, d, n), edges), line in zip(requests.items(), results, strict=True):
        numbers = iter(map(int, line.split()))
        pts = list(zip(numbers, numbers, numbers, strict=True))
        expected = bridge_tiles.higher(t, u, d, n) if high else reset.hook(u, t, d, n)
        assert pts == [(x, y, -z) for x, y, z in expected]
        assert len(pts) == len(set(pts)) == n+1
        assert all(pts[v] == (i, i, 0) for i, v in enumerate([0, d, n]))
        assert all(x <= y and z <= 0 and 0 <= x+y < 4 for x, y, z in pts[:-1])
        assert all(z < 0 for _, _, z in pts[1:d])
        assert all(z == 0 for _, _, z in pts[d:])
        def near(i, j):
            return sum(abs(x-y) for x, y in zip(pts[i], pts[j])) == 1
        assert all(near(i, i+1) for i in range(n))
        assert all(a+1 < b and near(a, b) for a, b in edges)
        shapes[high, n == d+4, d == u+2] += 1
        stats["contacts"] += len(edges)
        stats["positions"] += len(pts)
    assert len(shapes) == 6
    print("offers", forced.total(), dict(forced), "Lean drawings", len(requests), dict(stats))
    print("higher, short return, direct middle", dict(shapes))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
