"""Adversarial checks of the assembled evaluator and local slab contract."""
from collections import Counter
from itertools import product
from random import Random

from check_row_edits import cases, cyclic, force, run, times
from check_row_joins import stretch


def evaluator():
    # Query points encode the arguments of a call to the active route.
    # All ordinary and seam sites use the actual coordinates.
    rng = Random(500199)
    inputs, outputs = [], []
    stats = Counter()
    for n in range(7):
        for split in product(range(2), repeat=max(0, n-1)):
            for pay in product(range(2), repeat=n):
                ts, due = [0], [0]
                for p in pay:
                    ts.append(ts[-1]+2*rng.randrange(1, 7))
                    due.append(due[-1]+p*rng.randrange(1, 10))
                flags = [0, *split, 0][:n+1]
                inputs.append(" ".join(map(str, [n, *ts, *due, *flags])))
                cuts = sorted({0, n} | {i for i, f in enumerate(flags) if f})
                expected = [(0, 0, 0)]
                for a, b in zip(cuts, cuts[1:]):
                    if due[a] == due[b]:
                        ordinary = cyclic.track(ts[a:b+1], "slabs", {}, 0, 0)[1]
                        expected.extend((a+x, a+y, z) for x, y, z in ordinary[1:])
                        stats["ordinary blocks"] += 1
                    else:
                        expected.extend((-a-1, a+b, j) for j in range(1, ts[b]-ts[a]))
                        expected.append((b, b, 0))
                        stats["active blocks"] += 1
                outputs.append(expected)
                stats["positions"] += len(expected)
    lines = run("CheckTrackPlan", "\n".join(inputs)+"\n")
    for sample, out, expected in zip(inputs, lines, outputs, strict=True):
        flat = iter(map(int, out.split()))
        assert list(zip(flat, flat, flat, strict=True)) == expected, sample
    print("schedules", len(lines), dict(stats), flush=True)


def check(keep, markers, tags, credit, counts):
    n = len(markers)-1
    for a in range(n):
        for b in range(a+1, n+1):
            # Retain every credit possible for this clipping. Only a
            # clipped edge is forced to be at a track boundary.
            demand = sum(v for s, v in credit.items() if a <= s < b
                         and (not a or a < s) and (b == n or s+3 <= b))
            if not demand:
                continue
            counts["positive"] += 1
            counts["left clipped"] += a > 0
            counts["right clipped"] += b < n
            ts = markers[a:b+1]
            # Guards activate tags that the Python drawer ignores at
            # track endpoints. Exclude both guards from all checks.
            pre = [ts[0]-2] if a == 0 else []
            post = [ts[-1]+2] if b == n else []
            path = cyclic.track(pre+ts+post, "slabs", tags, 0, 0)[1]
            pts = [(x-len(pre), y-len(pre), z)
                   for x, y, z in path[2*len(pre):len(path)-2*len(post)]]
            assert len(pts) == ts[-1]-ts[0]+1 and len(set(pts)) == len(pts)
            assert all(sum(abs(x-y) for x, y in zip(p, q)) == 1 for p, q in zip(pts, pts[1:]))
            assert all(pts[t-ts[0]] == (i, i, 0) for i, t in enumerate(ts))
            for x, y, z in pts[:-1]:
                assert x <= y and z <= 0 and 0 <= x+y < 2*(b-a)+(b < n), (ts, tags, x, y, z)
            counts["terminal ray used"] += any(x+y == 2*(b-a) for x, y, z in pts[:-1])
            # Use only real retained H times strictly within the
            # block or at its endpoints. No credit for external hits.
            seen, score = {}, 0
            for t in keep:
                if not ts[0] <= t <= ts[-1]:
                    continue
                x, y, z = pts[t-ts[0]]
                for q in ((x-1, y, z), (x+1, y, z), (x, y-1, z), (x, y+1, z),
                          (x, y, z-1), (x, y, z+1)):
                    score += q in seen and seen[q]+1 < t
                seen[x, y, z] = t
            assert score >= demand, (ts, tags, demand, score)


def slabs():
    specs = {}
    for line in run("CheckRowEdits"):
        name, *parts = line.split()
        key, anchor, bonus, direct, *_ = map(int, parts)
        name = {"ret": "return", "repeatTile": "repeat"}.get(name, name)
        specs[key] = name, anchor, bonus, direct
    counts, seen, rng = Counter(), set(), Random(12)
    for key, word, table, price in cases():
        seen.add(key)
        name, a, b, direct = specs[key]
        for keep in (times(word), stretch(word, rng)):
            sites, markers, tags, _ = force(word, table, price, name, keep)
            credit = {markers.index(sites[a]): b}
            if direct:
                credit[markers.index(sites[-2])] = 1
            check(keep, markers, tags, credit, counts)
            counts["offers"] += 1
    assert len(seen) == len(specs) == 75 and counts["offers"] == 60584
    assert all(counts[k] for k in ("left clipped", "right clipped", "terminal ray used"))
    print("rules", len(seen), dict(counts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    evaluator()
    slabs()
