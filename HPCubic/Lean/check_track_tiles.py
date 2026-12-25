"""Challenge the four shape classes and the strict outer slab on real routes."""
from collections import Counter
from random import Random

from check_row_edits import cases, force, run, times
from check_row_joins import stretch
import cyclic


def main():
    groups = [set(map(int, s.split())) for s in run("CheckTrackTiles")]
    assert list(map(len, groups)) == [12, 49, 11, 3]
    settled, pairs, triples, flexible = groups
    assert len(set.union(*groups)) == 75
    rules = {}
    for line in run("CheckRowEdits"):
        name, *args = line.split()
        k, anchor, bonus, direct, pad, *drops = map(int, args)
        name = {"ret": "return", "repeatTile": "repeat"}.get(name, name)
        rules[k] = name, anchor, bonus, direct, pad, drops
    assert set(rules) == set.union(*groups)
    rng = Random(561)
    stats = Counter()
    seen = set()
    touch, cross, ray = set(), set(), set()
    for k, word, table, price in cases():
        if k in settled:
            continue
        name, anchor, bonus, direct, pad, drops = rules[k]
        seen.add(k)
        assert anchor == 0 and len(word) <= 6
        assert len(word)-len(drops) == (3 if k in triples else 2)
        assert pad == (k in flexible)
        for keep in (times(word), stretch(word, rng)):
            sites, marks, tags, dummy = force(word, table, price, name, keep)
            n = len(marks)-1
            assert n == 2+(k in triples)+bool(dummy)
            assert dummy == ({sites[-2]+2} if pad and sites[-1]-sites[-2] > 2 else set())
            assert marks == sorted([x for i, x in enumerate(sites) if i not in drops] + list(dummy))
            # Two neutral guards activate the left anchor. Remove their steps.
            _, pts = cyclic.track([-2, *marks, marks[-1]+2], "slabs", tags, 0, 0)
            pts = [(x-1, y-1, z) for x, y, z in pts[2:-2]]
            assert len(pts) == len(set(pts)) == marks[-1]+1
            assert all(pts[t] == (j, j, 0) for j, t in enumerate(marks))
            assert all(x <= y and z <= 0 and 0 <= x+y < 2*n for x, y, z in pts[:-1]), (k, word)
            assert all(sum(abs(a-b) for a, b in zip(x, y)) == 1 for x, y in zip(pts, pts[1:]))
            occupied = {}
            score = 0
            for t in keep:
                x, y, z = pts[t]
                for p in ((x-1,y,z), (x+1,y,z), (x,y-1,z), (x,y+1,z), (x,y,z-1), (x,y,z+1)):
                    score += p in occupied and occupied[p]+1 < t
                occupied[x, y, z] = t
            assert score >= bonus+direct, (k, word, score)
            stats[n] += 1
            stats["positions"] += len(pts)
            if n == 3:
                prefix = pts[:marks[2]]
                high = max(x+y for x, y, _ in prefix)
                if high >= 4:
                    touch.add(k)
                if high > 4:
                    cross.add(k)
                if any(x == y == 2 for x, y, _ in prefix):
                    ray.add(k)
    assert seen == pairs | triples | flexible
    assert touch == triples
    assert cross == {8, 138, 139, 154}
    assert ray == {152, 154}
    print("fixed tags", len(seen), "walks by width", dict(stats))
    print("before marker two, pass its diagonal", sorted(cross), "visit its column", sorted(ray))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
