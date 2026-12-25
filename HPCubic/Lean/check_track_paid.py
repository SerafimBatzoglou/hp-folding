"""Adversarial replay for paid ladders and reduction to complete tiles."""
from collections import Counter, defaultdict
from itertools import product
from random import Random

from check_calendar import fields
from check_row_edits import cases, run, times
from check_row_joins import stretch
import corners


def clips(keep, tag, spec, stats, tests):
    sites = [x for x in keep if x % 2 == 0]
    anchor, award, direct, pad, deleted = spec
    marks = [x for i, x in enumerate(sites) if i not in deleted]
    if pad and sites[-1] > sites[-2]+2:
        marks.insert(-1, sites[-2]+2)
    assert marks[anchor] == sites[anchor]
    n = len(marks)-1
    if direct:
        assert not pad and marks[n-1] == sites[-2] and marks[n]-1 in keep
        assert marks[n]-marks[n-1] > 2
    for a in range(n):
        if a > anchor and not direct:
            continue
        for z in range(a+1, n+1):
            # The clip fixes the corresponding margin to zero.
            # Otherwise try all distinct eligibility margins.
            for before, after in product(range(1 if a else 2), range(1 if z < n else 4)):
                def eligible(i):
                    return a <= i < z and before+i-a > 0 and i+3 <= z+after
                bill = award*eligible(anchor) + direct*eligible(n-1)
                if not bill:
                    continue
                stats["positive"] += 1
                if before+anchor == 0:
                    assert z == n and bill == 1 and eligible(n-1)
                    stats["direct alone"] += 1
                    stats["strict left clips"] += a > 0
                    case = 0
                    pair = marks[-2], marks[-1]-1
                else:
                    assert a == 0 and eligible(anchor)
                    if tag == 120:
                        case = 120
                        pair = marks[0], marks[1]-1
                    elif tag in (1, 146):
                        assert z < n or marks[-1]-marks[-2] == 2
                        case = 1
                        pair = marks[0]+1, marks[1]
                        stats["clipped leads"] += z < n
                    elif tag in (2, 3):
                        stats["long family"] += 1
                        continue
                    else:
                        assert z == n and 2 <= n <= anchor+3 <= 4
                        assert len(sites) <= 7 and 2 <= award <= 9
                        stats["compact"] += 1
                        continue
                assert bill == 1 and pair[0] in keep and pair[1] in keep
                assert pair[0]+1 < pair[1]
                # Bound only interpreter output, keeping long patterns
                # in all the charge and clipping assertions above.
                if z-a <= 8:
                    ts = tuple(x-marks[a] for x in marks[a:z+1])
                    tests[case, ts].add((after == 0, pair[0]-marks[a], pair[1]-marks[a]))


def geometry(tests):
    inp = "".join(" ".join(map(str, (case, *ts)))+"\n" for case, ts in tests)
    lines = run("CheckTrackPaid", inp)
    stats = Counter()
    for ((case, ts), contacts), line in zip(tests.items(), lines, strict=True):
        coords = iter(map(int, line.split()))
        path = list(zip(coords, coords, coords, strict=True))
        expected = [(0, 0, 0)]
        for i, (a, b) in enumerate(zip(ts, ts[1:])):
            walk = corners.walk(i, b-a, "O", 1 if case == 1 else b-a-1)
            expected.extend((x, y, -z) for x, y, z in list(walk)[1:])
        assert path == expected and len(path) == len(set(path)) == ts[-1]+1
        assert all(path[t] == (i, i, 0) for i, t in enumerate(ts))
        def distance(a, b):
            return sum(abs(x-y) for x, y in zip(path[a], path[b]))
        assert all(distance(j, j+1) == 1 for j in range(ts[-1]))
        for free, a, b in contacts:
            assert a+1 < b and distance(a, b) == 1
            for x, y, z in path[:-1]:
                assert x <= y and z <= 0 and 0 <= x+y < 2*(len(ts)-1)+free
        stats["early end ray"] += any(x+y == 2*(len(ts)-1) for x, y, z in path[:-1])
        stats["positions"] += len(path)
        stats[{0: "direct only", 1: "lead", 120: "one gap"}[case]] += 1
    assert all(stats[k] for k in ("early end ray", "direct only", "one gap", "lead"))
    print("Lean drawings", len(tests), dict(stats))


def main():
    specs, tests, stats = fields(), defaultdict(set), Counter()
    rng = Random(39500199)
    seen = set()
    for tag, word, _, _ in cases():
        seen.add(tag)
        for keep in (times(word), stretch(word, rng)):
            clips(keep, tag, specs[tag], stats, tests)
    assert len(seen) == 75
    assert all(stats[k] for k in ("strict left clips", "clipped leads", "long family", "compact"))
    print("tags", len(seen), dict(stats), flush=True)
    geometry(tests)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
