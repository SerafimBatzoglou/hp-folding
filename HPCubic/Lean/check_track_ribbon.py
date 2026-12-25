"""Replay seven printed Lean walks and their expanded contact times."""
from collections import Counter
from itertools import product
from random import Random

from check_row_edits import cases, force, run, times
from check_row_joins import stretch
from ribbon_rows import path
import cyclic

ROUTES = {92: "five", 94: "arches", 95: "arches", 96: "arches", 97: "arches",
          152: "repeat", 154: "shifted"}


def heights(tag, sites, keep):
    gap = [b-a for a, b in zip(sites, sites[1:])]
    if tag == 92:
        return gap[2]//2-2, 0, 0
    if tag in (94, 95):
        i = tag-93
        t = keep[keep.index(sites[i])+2]
        return (t-sites[i]-3)//2, (sites[i+1]-t-3)//2, 0
    if tag in (96, 97):
        i = tag-96
        return gap[i]//2-2, gap[i+2]//2-2, 0
    if tag == 152:
        return gap[0]//2-2, gap[3]//2-2, 0
    return gap[0]//2-1, gap[1]//2-2, gap[4]//2-2


def main():
    rng = Random(92154)
    requests = {}
    forced = Counter()
    fees = {}
    for line in run("CheckRowEdits"):
        _, tag, _, bonus, *_ = line.split()
        fees[int(tag)] = int(bonus)
    for key, word, table, price in cases():
        if key not in ROUTES:
            continue
        for keep in (times(word), *(stretch(word, rng) for _ in range(3))):
            sites, marks, tags, dummy = force(word, table, price, ROUTES[key], keep)
            assert not dummy
            k = 3 if key >= 100 else 2
            assert len(marks) == k+1
            h = heights(key, sites, keep)
            assert min(h) >= 0
            _, trace = cyclic.track([-2, *marks, marks[-1]+2], "slabs", tags, 0, 0)
            pts = [(x-1, y-1, z) for x, y, z in trace[2:-2]]
            assert len(pts) == sites[-1]+1
            assert all(pts[v] == (i, i, 0) for i, v in enumerate(marks))
            old, common = requests.setdefault((key, *h), (pts, set(keep)))
            assert old == pts
            common.intersection_update(keep)
            forced[key] += 1
    assert set(forced) == ROUTES.keys()
    for tag in ROUTES:
        axes = 1 if tag == 92 else 3 if tag == 154 else 2
        for h in product((0, 1, 2, 7, 107), repeat=axes):
            requests.setdefault((tag, *h, *([0]*(3-axes))), None)
    samples = "".join(" ".join(map(str, row))+"\n" for row in requests)
    results = run("CheckTrackRibbon", samples)
    stats = Counter()
    counts = Counter()
    for ((tag, a, b, c), info), line in zip(requests.items(), results, strict=True):
        witnesses, positions = line.split("|")
        numbers = iter(map(int, positions.split()))
        pts = list(zip(numbers, numbers, numbers, strict=True))
        k = 3 if tag >= 100 else 2
        assert pts == [(x, y, -z) for x, y, z in path(tag, a, b, c)]
        assert len(pts) == len(set(pts))
        assert pts[0] == (0, 0, 0) and pts[-1] == (k, k, 0)
        assert all(x <= y and z <= 0 and 0 <= x+y < 2*k for x, y, z in pts[:-1])
        def near(i, j):
            return sum(abs(x-y) for x, y in zip(pts[i], pts[j])) == 1
        assert all(near(i, i+1) for i in range(len(pts)-1))
        numbers = iter(map(int, witnesses.split()))
        edges = list(zip(numbers, numbers, strict=True))
        assert len(edges) == len(set(edges)) == fees[tag]
        assert all(0 <= i and i+1 < j < len(pts) and near(i, j) for i, j in edges)
        if info is not None:
            expected, common = info
            assert pts == expected
            assert all(i in common and j in common for i, j in edges)
        counts[tag] += 1
        stats["contacts"] += len(edges)
        stats["positions"] += len(pts)
    print("offers", forced.total(), dict(forced))
    print("Lean drawings", len(requests), dict(counts), dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
