"""Compare Lean underpasses with the delay construction in reset.py."""
from collections import Counter
from itertools import accumulate, product
from random import Random

from check_row_edits import cases, force, run, times
from check_row_joins import stretch
import corners
import reset
import slabs


def physical(requests):
    rng = Random(56122145)
    stats = Counter()
    for key, word, table, price in cases():
        if key not in (5, 6, 122, 145):
            continue
        for keep in (times(word), *(stretch(word, rng) for _ in range(6))):
            sites, marks, _, dummy = force(word, table, price, "pad", keep)
            h, d = sites[1:3]
            assert marks[:3] == [0, h, d] and marks[3] == d+2 and sites[-1] == marks[-1]
            assert dummy == ({marks[3]} if sites[-1] > d+2 else set())
            t = keep[keep.index(h)+1] - h
            assert h >= 4 and h % 2 == 0 and t % 2 and 3 <= t <= d-h-3 and d in keep
            requests.add((0, t, tuple(marks)))
            stats[key] += 1
            stats["insertions"] += bool(dummy)
    assert all(stats[i] for i in (5, 6, 122, 145, "insertions"))
    print("physical cases", dict(stats), flush=True)


def main():
    requests = set()
    physical(requests)
    for h, t, rest, rev, suffix in product((4, 6, 22), (3, 5, 11, 101), (3, 5, 7, 103),
                                           range(2), ((), (4,), (2, 12, 8))):
        tail = (*suffix, 2) if rev else (2, *suffix)
        requests.add((rev, t, tuple(accumulate((h, t+rest, *tail), initial=0))))
    ordered = sorted(requests)
    samples = "".join(" ".join(map(str, (r, t, *ts)))+"\n" for r, t, ts in ordered)
    results = run("CheckTrackUnder", samples)
    stats = Counter()
    for (rev, t, ts), line in zip(ordered, results, strict=True):
        data = iter(map(int, line.split()))
        pts = list(zip(data, data, data, strict=True))
        moves = {}
        assert reset.apply(moves, ts, 1, "delay", (2, t, len(ts) if rev else 0)) == 2
        if ts[2]-ts[1]-t == 3:
            assert moves[1] == list(slabs.under(1, t))
            stats["short exits"] += 1
        expected = [(0, 0, 0)]
        for i, (a, b) in enumerate(zip(ts, ts[1:])):
            segment = moves.get(i, list(corners.walk(i, b-a, "O", b-a-1)))
            assert segment[0] == (i, i, 0)
            expected.extend((x, y, -z) for x, y, z in segment[1:])
        assert pts == expected, (rev, t, ts)
        assert len(pts) == len(set(pts)) == ts[-1]+1
        assert all(pts[x] == (i, i, 0) for i, x in enumerate(ts))
        assert all(x <= y and z <= 0 and 0 <= x+y < 2*(len(ts)-1) for x, y, z in pts[:-1])
        assert max(x+y for x, y, z in pts[:ts[2]]) == 4
        assert min(x+y for x, y, z in pts[ts[2]+1:]) > 4
        def adjacent(i, j):
            return sum(abs(x-y) for x, y in zip(pts[i], pts[j])) == 1
        assert all(adjacent(i, i+1) for i in range(ts[-1]))
        for center in ts[1:3]:
            assert adjacent(ts[1]+t, center) and abs(ts[1]+t-center) > 1
            stats["contacts"] += 1
        stats["reflected"] += rev
        stats["positions"] += len(pts)
    print("distinct Lean drawings", len(ordered), dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
