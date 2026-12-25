"""Check the two-reading adjacency charge, including its perfect-pairing guard."""
from collections import Counter
from random import Random


def pairs(s):
    a = set()
    for x in sorted(s, reverse=True):
        if x+2 in s and x+2 not in a:
            a.add(x)
    return a


def audit(x, y, stats):
    d = pairs(x)
    y_right = {-t for t in pairs({-v for v in y})}
    y_left = pairs(y)
    m = {z for z in y_right if z-1 in x and z+1 in x}
    n = {z for z in y_left if z-1 in x and z+1 in x}
    long_marked = {v for v in d if v-2 not in x and v-1 in y}
    used = {v for v in x if v-2 in x}
    assert {v+1 for v in m | n} <= used
    assert len(used)+len(long_marked) <= 2*len(d)
    if 2*len(y_right) != len(y):
        stats["without guard fails"] += len(m)+len(n)+len(long_marked) > 2*len(d)
        return
    assert not y_right & y_left
    assert len(m)+len(n)+len(long_marked) <= 2*len(d)
    stats["perfect"] += 1
    stats["two positive counts"] += bool(m and n)
    stats["tight with a long mark"] += bool(long_marked and
                                            len(m)+len(n)+len(long_marked) == 2*len(d))


if __name__ == "__main__":
    assert __debug__
    stats = Counter()
    for mask in range(1 << 16):
        x, y = [{i for i in range(p, 16, 2) if mask >> i & 1} for p in (0, 1)]
        audit(x, y, stats)
        audit(y, x, stats)
    rng = Random(2618)
    for _ in range(4000):
        x = {i for i in range(0, 100, 2) if rng.randrange(2)}
        y = {z for i in range(1, 100, 4) if rng.randrange(2) for z in (i, i+2)}
        audit(x, y, stats)
    assert stats["without guard fails"] and stats["tight with a long mark"]
    print(dict(stats))
