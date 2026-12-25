"""Enumerate physical words and arbitrary partner deletions, testing slot placement."""

from bisect import bisect_right
from collections import Counter, defaultdict
from itertools import combinations
from audit_whole_units import heads


def check(c, y, P, stats):
    if not c or not y:
        return
    rest = set(y)
    label = {}
    while rest:
        i = min(rest)
        rest.remove(i)
        if i + 2 in rest:
            rest.remove(i + 2)
            label[i + 1] = (i + 2, 4)
        else:
            label[i + 1] = (i, 2)
    vals = sorted(label.values())
    free = [x for x in c if x - 1 not in y and x + 1 not in y]
    for size in range(1, len(label) + 1):
        for V in combinations(sorted(label), size):
            assert all((w - v) % P >= 4 for v in V for w in V if v != w)
            slot = {}
            for x in free:
                key = vals[bisect_right(vals, (x, 5)) % len(vals)]
                before = V[bisect_right(V, x) - 1]
                after = V[bisect_right(V, x) % len(V)]
                assert (x - before) % P >= label[before][1] and (after - x) % P >= 4
                assert slot.setdefault(key, before) == before
            stats["retentions"] += 1
            stats["coalescing"] += len(set(slot.values())) < len(slot)
            stats["with singleton"] += any(label[i][1] == 2 for i in V)


if __name__ == "__main__":
    counts = Counter()
    for k in range(1 << 12):
        e = [i for i in range(0, 12, 2) if k >> i & 1]
        o = [i for i in range(1, 12, 2) if k >> i & 1]
        for x, y in ((e, o), (o, e)):
            for s in (1, -1):
                check([s * i for i in heads(x)], {s * i for i in y}, 16, counts)
    print(counts)
