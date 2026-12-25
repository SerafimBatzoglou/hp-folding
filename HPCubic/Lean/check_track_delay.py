"""Compare delay to Python's choice of the intermediate H and suffix."""
from collections import Counter
from random import Random

from check_row_edits import cases, force, run, times
from check_row_joins import stretch
import corners
import reset


def main():
    rng = Random(3500)
    seen = set()
    stats = Counter()
    requests = {}
    for key, word, table, price in cases():
        if key != 3 or word in seen:
            continue
        seen.add(word)
        for keep in (times(word), stretch(word, rng)):
            sites, marks, tags, dummy = force(word, table, price, "delay", keep)
            assert sites == marks and not dummy
            h = sites[1]
            a, b = (keep[keep.index(h)+i]-h for i in (1, 2))
            step = b if h == 2 else a
            kind, data = tags[h]
            assert kind == "delay" and data == (2, step, len(word)-3)
            assert step % 2 and 3 <= step <= sites[2]-h-3
            stats["forced"] += 1
            stops = {3, len(word)}
            if len(word) > 4:
                stops.add(rng.randrange(4, len(word)))
            for n in sorted(stops):
                # Limit very long evaluations but always sample the minimum truncation.
                if n > 4 and word[0] not in (0, 10):
                    continue
                if n > 16 and word[1:] != (13,)+(10,)*50+(0,):
                    continue
                ts = tuple(sites[:n+1])
                requests[a, b, ts] = (data, n < len(word))
    assert seen
    samples = "".join(" ".join(map(str, (a, b, *ts)))+"\n" for a, b, ts in requests)
    results = run("CheckTrackDelay", samples)
    for ((a, b, ts), (data, cut)), line in zip(requests.items(), results, strict=True):
        numbers = iter(map(int, line.split()))
        pts = list(zip(numbers, numbers, numbers, strict=True))
        moves = {}
        assert reset.apply(moves, ts, 1, "delay", data) == 2
        expected = [(0, 0, 0)]
        for i, (u, v) in enumerate(zip(ts, ts[1:])):
            seg = moves.get(i, list(corners.walk(i, v-u, "O", v-u-1)))
            assert seg[0] == (i, i, 0)
            expected.extend((x, y, -z) for x, y, z in seg[1:])
        assert pts == expected, (a, b, ts)
        assert len(pts) == len(set(pts)) == ts[-1]+1
        assert all(pts[t] == (i, i, 0) for i, t in enumerate(ts))
        limit = 2*(len(ts)-1)
        assert all(x <= y and z <= 0 and 0 <= x+y < limit+cut for x, y, z in pts[:-1])
        def adjacent(i, j):
            return sum(abs(x-y) for x, y in zip(pts[i], pts[j])) == 1
        assert all(adjacent(i, i+1) for i in range(ts[-1]))
        for center in ts[1:3]:
            corner = ts[1]+data[1]
            assert adjacent(corner, center) and abs(corner-center) > 1
            stats["contacts"] += 1
        stats["short" if ts[1] == 2 else "long"] += 1
        stats["clipped"] += cut
        stats["positions"] += len(pts)
    assert all(stats[k] for k in ("short", "long", "clipped"))
    print("Lean delay drawings", len(requests), dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
