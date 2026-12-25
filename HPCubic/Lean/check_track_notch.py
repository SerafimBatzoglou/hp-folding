"""Compare each notch against the dispatched Python walk and both edge formulas."""
from collections import Counter, defaultdict
from itertools import product
from random import Random

from check_row_edits import cases, force, run, times
from check_row_joins import stretch
import cyclic
import notched
import spaced

ROUTES = {155: "early", 156: "late", 159: "notch", 160: "notch"}


def witnesses(u, c, d, early, strong):
    edges = {(0, u+1), (u+1, d), (u+2, d+1), (c, d+1)}
    if early or strong:
        edges.add((u, d-1))
    if not early or strong:
        edges.add((u, u+3))
    if strong:
        edges.add((u+3, c) if early else (c, d-1))
    return edges


def main():
    rng = Random(155160)
    requests = defaultdict(set)
    forced = Counter()
    fees = {}
    dispatched = {}
    for line in run("CheckRowEdits"):
        _, tag, _, bonus, *_ = line.split()
        fees[int(tag)] = int(bonus)
    for key, word, table, price in cases():
        if key not in ROUTES:
            continue
        for keep in (times(word), stretch(word, rng), stretch(word, rng)):
            name = ROUTES[key]
            sites, marks, tags, dummy = force(word, table, price, name, keep)
            _, u, a, c, d, n = sites
            assert marks == [0, d, d+2] and n == d+2 and a == u+2 and not dummy
            assert tags[0][0] == name and u >= 2 and u+4 <= c <= d-2
            early, strong = key in (155, 159), key in (155, 156)
            assert d == c+2 if early else c == u+4
            edges = witnesses(u, c, d, early, strong)
            assert len(edges) == fees[key]
            assert all(i in keep and j in keep and i+1 < j for i, j in edges)
            requests[u, c, d].update(edges)
            _, path = cyclic.track([-2, *marks, n+2], "slabs", tags, 0, 0)
            pts = [(x-1, y-1, z) for x, y, z in path[2:-2]]
            assert dispatched.setdefault((u, c, d), pts) == pts
            forced[key] += 1
    assert set(forced) == ROUTES.keys()
    for u, g, early in product((2, 4, 6, 100, 512), (2, 4, 8, 102, 514), (False, True)):
        c = u+2+g if early else u+4
        d = u+4+g
        requests[u, c, d].update(witnesses(u, c, d, early, g > 2))
    samples = "".join(" ".join(map(str, row))+"\n" for row in requests)
    results = run("CheckTrackNotch", samples)
    stats = Counter()
    for ((u, c, d), edges), line in zip(requests.items(), results, strict=True):
        numbers = iter(map(int, line.split()))
        pts = list(zip(numbers, numbers, numbers, strict=True))
        if (u, c, d) in dispatched:
            assert dispatched[u, c, d] == pts
        g = d-u-4
        for early in (False, True):
            if (d == c+2 if early else c == u+4):
                cube = notched.cube(u, 2 if early else 3, g)
                assert pts == [(x, y, -z) for x, y, z in cube]
                if g > 2:
                    assert pts == [(x, y, -z) for x, y, z in spaced.short(u, g, early)]
        assert len(pts) == len(set(pts)) == d+3
        assert all(pts[v] == (i, i, 0) for i, v in enumerate([0, d, d+2]))
        assert all(x <= y and z <= 0 and 0 <= x+y < 4 for x, y, z in pts[:-1])
        def near(i, j):
            return sum(abs(x-y) for x, y in zip(pts[i], pts[j])) == 1
        assert all(near(i, i+1) for i in range(d+2))
        assert all(i+1 < j and near(i, j) for i, j in edges)
        stats["contacts"] += len(edges)
        stats["positions"] += len(pts)
    print("offers", forced.total(), dict(forced), "Lean drawings", len(requests), dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
