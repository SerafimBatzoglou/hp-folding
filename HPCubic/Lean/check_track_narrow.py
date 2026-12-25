"""Check both entrances and all nine rows, including rare slack patterns."""
from collections import Counter, defaultdict
from itertools import accumulate, product
from random import Random

from check_row_edits import cases, force, run, times
from check_row_joins import stretch
import cyclic
import narrow


def main():
    rng = Random(88137)
    expected = {}
    contacts = defaultdict(set)
    forced = Counter()
    rows = Counter()

    def add(stamps, n, tags, direct):
        _, a, b, u, c, w, d = stamps
        assert tags[0] == ("narrow", stamps)
        args = (*stamps[1:], n)
        _, path = cyclic.track([-2, 0, d, n, n+2], "slabs", tags, 0, 0)
        pts = [(x-1, y-1, z) for x, y, z in path[2:-2]]
        assert expected.setdefault(args, pts) == pts
        contacts[args].update({(a, u), (b, u), (u, c), (u, w)})
        if direct:
            assert n-d >= 4
            contacts[args].add((d, n-1))

    for key, word, table, price in cases():
        if key not in (88, 89, 136, 137):
            continue
        offset = key < 100
        name = "offset" if offset else "narrow"
        for keep in (times(word), stretch(word, rng), stretch(word, rng)):
            sites, marks, tags, dummy = force(word, table, price, name, keep)
            _, u, d, n = sites
            assert marks == [0, d, n] and not dummy
            j = keep.index(u)
            a, b = keep[1+offset:3+offset]
            c, w = keep[j+1:j+3]
            direct = key % 2
            assert not direct or n-1 in keep
            add((0, a, b, u, c, w, d), n, tags, direct)
            forced[key] += 1
    assert set(forced) == {88, 89, 136, 137}
    for extra in product((0, 1, 12), repeat=6):
        gaps = tuple(m+2*e for m, e in zip(narrow.slabs.MINIMUM, extra))
        edges, path, _ = narrow.select(gaps, False)
        row = next(i for i, r in enumerate(narrow.FOUR) if r[1:] == (edges, path))
        rows[row] += 1
        stamps = tuple(accumulate(gaps, initial=0))
        for tail in (2, 4, 54):
            add(stamps, stamps[-1]+tail, {0: ("narrow", stamps)}, tail > 2)
    assert set(rows) == set(range(9))
    samples = "".join(" ".join(map(str, row))+"\n" for row in expected)
    results = run("CheckTrackNarrow", samples)
    stats = Counter()
    for (args, path), line in zip(expected.items(), results, strict=True):
        *_, d, n = args
        numbers = iter(map(int, line.split()))
        pts = list(zip(numbers, numbers, numbers, strict=True))
        assert pts == path, args
        assert len(pts) == len(set(pts)) == n+1
        assert all(pts[j] == (i, i, 0) for i, j in enumerate((0, d, n)))
        assert all(x <= y and z <= 0 and 0 <= x+y < 4 for x, y, z in pts[:-1])
        assert all(x <= 0 for x, _, _ in pts[:d])
        assert all(x == 1 for x, _, _ in pts[d:n])
        def near(i, j):
            return sum(abs(a-b) for a, b in zip(pts[i], pts[j])) == 1
        assert all(near(i, i+1) for i in range(n))
        assert all(a+1 < b and near(a, b) for a, b in contacts[args])
        stats["contacts"] += len(contacts[args])
        stats["positions"] += len(pts)
    print("offers", forced.total(), dict(forced), "row coverage", dict(rows))
    print("Lean drawings", len(expected), dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
