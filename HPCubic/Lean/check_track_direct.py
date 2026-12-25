"""Compare the direct evaluator, including distinct choices for label 18."""
from collections import Counter, defaultdict
from itertools import product
from random import Random

from check_row_edits import cases, force, run, times
from check_row_joins import stretch
import cyclic
import exchange

ROUTES = {98: "relaxed", 99: "relaxed", 108: "relaxed",
          102: "direct3", 103: "direct3", 104: "direct4", 105: "direct4", 158: "direct5"}


def main():
    rng = Random(102158)
    requests = defaultdict(set)
    forced = Counter()
    fees = {}
    dispatched = {}
    choices = set()
    for line in run("CheckRowEdits"):
        _, tag, _, bonus, *_ = line.split()
        fees[int(tag)] = int(bonus)
    for key, word, table, price in cases():
        if key not in ROUTES:
            continue
        for keep in (times(word), stretch(word, rng), stretch(word, rng)):
            name = ROUTES[key]
            sites, marks, tags, dummy = force(word, table, price, name, keep)
            u, d, n = sites[1], sites[2], sites[-1]
            assert marks == [0, d, n] and d == u+2 and n >= d+4 and not dummy
            assert tags[0][0] == name
            probe = (key == 158 or word[2] in (5, 15) or
                     (key in (98, 99) and word[2] == 18))
            t = keep[keep.index(d)+2] if probe else d+3
            if word[2] == 18 and keep[keep.index(d)+2] != d+3:
                choices.add((key, probe))
            edges = {(0, d+1), (u, d+1)}
            if key in (102, 103, 104, 158):
                edges.add((1, u))
            if probe or len(word) == 4:
                edges.add((u, t))
            if word[-1] in (8, 18):
                edges.add((d, n-1))
            if len(word) == 4:
                edges.add((d+2, n-1))
            assert len(edges) >= fees[key]
            assert len(edges) == fees[key] + int(key == 98 and word[2] == 18)
            assert all(i in keep and j in keep and i+1 < j for i, j in edges)
            requests[u, d, t, n].update(edges)
            _, path = cyclic.track([-2, *marks, n+2], "slabs", tags, 0, 0)
            pts = [(x-1, y-1, z) for x, y, z in path[2:-2]]
            assert dispatched.setdefault((u, d, t, n), pts) == pts
            forced[key] += 1
    assert set(forced) == ROUTES.keys()
    assert choices == {(98, True), (99, True), (103, False), (158, True)}
    for u, reach, rise in product((2, 4, 6, 100), (0, 2, 4, 100), (0, 2, 4, 102)):
        d = u+2
        t = d+3+reach
        n = t+3+rise
        requests[u, d, t, n].update({(0, d+1), (u, d+1), (u, t), (d, n-1), (d+2, n-1)})
        requests[u, d, d+3, d+4].update({(0, d+1), (u, d+1), (d, d+3)})
    samples = "".join(" ".join(map(str, row))+"\n" for row in requests)
    results = run("CheckTrackDirect", samples)
    stats = Counter()
    shapes = Counter()
    for ((u, d, t, n), edges), line in zip(requests.items(), results, strict=True):
        numbers = iter(map(int, line.split()))
        pts = list(zip(numbers, numbers, numbers, strict=True))
        if (u, d, t, n) in dispatched:
            assert dispatched[u, d, t, n] == pts
        expected = exchange.direct(u, d, n, 4 if n == d+4 else 5, t)
        assert pts == [(x, y, -z) for x, y, z in expected]
        if t == d+3:
            assert pts == [(x, y, -z) for x, y, z in exchange.direct(u, d, n, 8)]
        assert len(pts) == len(set(pts)) == n+1
        assert all(pts[v] == (i, i, 0) for i, v in enumerate([0, d, n]))
        assert all(x <= y and z <= 0 and 0 <= x+y < 4 for x, y, z in pts[:-1])
        def near(i, j):
            return sum(abs(x-y) for x, y in zip(pts[i], pts[j])) == 1
        assert all(near(i, i+1) for i in range(n))
        assert all(i+1 < j and near(i, j) for i, j in edges)
        shapes[n == d+4, t > d+3, n > t+3] += 1
        stats["contacts"] += len(edges)
        stats["positions"] += len(pts)
    assert len(shapes) == 5
    print("offers", forced.total(), dict(forced), "Lean drawings", len(requests), dict(stats))
    print("short, extended staircase, extended arch", dict(shapes))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
