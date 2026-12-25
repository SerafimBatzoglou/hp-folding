"""Challenge the Lean two-contact detour against the original Python walks."""
from collections import Counter
from itertools import product, accumulate
from random import Random

from check_row_edits import cases, force, run, times
from check_row_joins import stretch
import corners


def physical(requests):
    rng = Random(4121144)
    stats = Counter()
    for key, word, table, price in cases():
        if key not in (4, 121, 144):
            continue
        for keep in (times(word), *(stretch(word, rng) for _ in range(6))):
            sites, marks, _, dummy = force(word, table, price, "pad", keep)
            assert sites[0] == marks[0] == 0 and len(sites) == 3
            assert marks[1] == sites[1] and marks[2] == sites[1]+2
            assert dummy == ({marks[2]} if sites[2] > marks[2] else set())
            assert sites[1] in keep
            t = keep[1]
            assert t % 2 and 3 <= t <= marks[1]-5
            requests.add((0, t, tuple(marks)))
            stats[key] += 1
            stats["insertions"] += bool(dummy)
    assert all(stats[i] for i in (4, 121, 144, "insertions"))
    print("physical cases", dict(stats), flush=True)


def main():
    requests = set()
    physical(requests)
    # Extra gaps force the general assembly to work at nonzero offsets.
    for t, tail, pre, post in product(range(3, 20, 2), range(5, 22, 2),
                                       [(), (2,), (8, 6)], [(), (4,), (2, 10)]):
        gaps = (*pre, t+tail, 2, *post)
        requests.add((len(pre), t, tuple(accumulate(gaps, initial=0))))
    for t, tail in ((3, 101), (101, 5), (101, 105)):
        requests.add((0, t, (0, t+tail, t+tail+2)))
    cases_sorted = sorted(requests)
    samples = "".join(" ".join(map(str, (k, t, *ts)))+"\n" for k, t, ts in cases_sorted)
    results = run("CheckTrackPad", samples)
    stats = Counter()
    for (k, t, ts), line in zip(cases_sorted, results, strict=True):
        data = iter(map(int, line.split()))
        pts = list(zip(data, data, data, strict=True))
        expected = [(0, 0, 0)]
        for j, (a, b) in enumerate(zip(ts, ts[1:])):
            walk = corners.walk(j, b-a, "R" if j == k else "O", t if j == k else b-a-1)
            expected.extend((x, y, -z) for x, y, z in list(walk)[1:])
        assert pts == expected, (k, t, ts)
        assert len(set(pts)) == len(pts) == ts[-1]+1
        assert all(pts[x] == (j, j, 0) for j, x in enumerate(ts))
        assert all(x <= y and z <= 0 and 0 <= x+y < 2*(len(ts)-1) for x, y, z in pts[:-1])
        def adjacent(i, j):
            return sum(abs(x-y) for x, y in zip(pts[i], pts[j])) == 1
        assert all(adjacent(i, i+1) for i in range(ts[-1]))
        corner = ts[k]+t
        for center in ts[k:k+2]:
            assert adjacent(corner, center) and abs(corner-center) > 1
            stats["contacts"] += 1
        stats["positions"] += len(pts)
        stats["offset"] += k > 0
        stats["suffix"] += k+3 < len(ts)
    print("distinct Lean drawings", len(results), dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
