"""Compare both Lean join geometries with exchange.apply after deletion."""
from collections import Counter
from random import Random

from check_row_edits import cases, force, run, times
from check_row_joins import stretch
import corners
import exchange


def main():
    rng = Random(2500)
    seen = set()
    stats = Counter()
    requests = {}
    for key, word, table, price in cases():
        if key != 2 or word in seen:
            continue
        seen.add(word)
        for keep in (times(word), stretch(word, rng), stretch(word, rng)):
            sites, marks, tags, dummy = force(word, table, price, "join", keep)
            assert marks == [0, *sites[2:]] and not dummy
            kind, data = tags[0]
            t = keep[1]
            assert kind == "join" and data == (2, t, len(word)-3)
            assert t % 2 and t >= 3 and t+5 <= marks[1]
            assert marks[-1] == marks[-2]+2
            stats["forced"] += 1
            size = len(marks)-1
            cuts = set(range(2, min(6, size)+1)) | {size}
            if size > 7:
                cuts.add(rng.randrange(6, size))
            for n in sorted(cuts):
                if n > 16 and word[1] != 10:
                    continue
                ts = tuple(marks[:n+1])
                requests[t, ts] = (data, n < size)
    assert seen
    samples = "".join(" ".join(map(str, (t, *ts)))+"\n" for t, ts in requests)
    results = run("CheckTrackJoined", samples)
    for ((t, ts), (data, cut)), line in zip(requests.items(), results, strict=True):
        numbers = iter(map(int, line.split()))
        pts = list(zip(numbers, numbers, numbers, strict=True))
        moves = {}
        assert exchange.apply(moves, ts, 0, "join", data) == 2
        expected = [(0, 0, 0)]
        for i, (u, v) in enumerate(zip(ts, ts[1:])):
            if i in moves:
                seg = moves[i]
            elif i == 1 and data[2]:
                continue  # exchange.joined already includes this interval.
            else:
                seg = list(corners.walk(i, v-u, "O", v-u-1))
            assert seg[0] == (i, i, 0)
            expected.extend((x, y, -z) for x, y, z in seg[1:])
        assert pts == expected, (t, ts)
        assert len(pts) == len(set(pts)) == ts[-1]+1
        assert all(pts[x] == (i, i, 0) for i, x in enumerate(ts))
        limit = 2*(len(ts)-1)
        assert all(x <= y and z <= 0 and 0 <= x+y < limit+cut for x, y, z in pts[:-1])
        def adjacent(i, j):
            return sum(abs(x-y) for x, y in zip(pts[i], pts[j])) == 1
        assert all(adjacent(i, i+1) for i in range(ts[-1]))
        for center in ts[:2]:
            assert adjacent(t, center) and abs(t-center) > 1
            stats["contacts"] += 1
        stats["short" if ts[2] == ts[1]+2 else "long"] += 1
        stats["clipped"] += cut
        stats["two gaps clipped"] += cut and len(ts) == 3
        stats["positions"] += len(pts)
    assert all(stats[k] for k in ("short", "long", "two gaps clipped"))
    print("Lean join drawings", len(requests), dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
