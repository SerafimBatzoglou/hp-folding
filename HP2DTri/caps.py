"""Read finite end layouts and derive their geometry and offers. See ENDS.md."""

import json
from functools import cache
from itertools import product
from pathlib import Path
from strip import INITIAL

DIRECTIONS = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))
LIMIT = 12


def add(a, d, k=1):
    return (a[0] + d[0] * k, a[1] + d[1] * k)


def unit(a, b):
    return (b[0] - a[0], b[1] - a[1]) in DIRECTIONS


def route(road, n, q):
    if n == 0:
        return []
    if len(road) == 1:
        return list(road)
    a, b, d = road
    if n == 1:
        return [a if unit(a, q) else b]
    # First ray gets the odd extra cell precisely when it can turn into b.
    k = (n + int(unit(add(a, d), b))) // 2
    return [add(a, d, j) for j in range(k)] + [
        add(b, d, j) for j in reversed(range(n - k))
    ]


def interior(tiles, gaps, tail):
    if tiles is None:
        return [(j, 0) for j in range(-tail, 1)]
    h, roads, d = tiles
    p = [add(h[0], d, j) for j in reversed(range(tail + 1))]
    for q, r, n in zip(h[1:], roads, gaps):
        p.extend(route(r, n, q))
        p.append(q)
    return p


def validate(tiles):
    """Test whole rays by a finite intersection bound. Requires assertions."""
    h, roads, d = tiles
    assert 1 <= len(roads) <= LIMIT and len(h) == 1 + len(roads) and h[-1] == (0, 0)
    used = set()

    def register(p, step=None):
        assert max(map(abs, p)) <= LIMIT
        if step is not None:
            assert step in DIRECTIONS and step[0] <= 0
        for j in range(4 * LIMIT + 1 if step else 1):
            q = add(p, step, j) if step else p
            x, y = q
            assert x <= int(y > 0) and q not in used
            used.add(q)

    for p in h:
        register(p)
    register(add(h[0], d), d)
    for p, q, r in zip(h, h[1:], roads):
        assert unit(p, q)
        if len(r) == 1:
            register(r[0])
            assert unit(p, r[0]) and unit(r[0], q)
        elif len(r) == 3:
            a, b, v = r
            assert unit(p, a) and unit(a, b) and unit(b, q)
            assert unit(add(a, v), b) or unit(a, add(b, v))
            assert unit(a, q) or unit(p, b)
            register(a, v)
            register(b, v)
        else:
            assert not r

    def record(s):
        i = max(
            [-1 if (-1, 0) in h else 0]
            + [x - s + 1 for x, y in used if y * (2 * s - 1) > 0]
        )
        return (i, int((i - 1 + s, 2 * s - 1) in h))

    state = (record(0), record(1))
    v = sum(unit(p, q) for i, p in enumerate(h) for q in h[:i]) - len(roads)
    v += sum(unit(p, (1, 0)) for p in h[:-1])
    return state, v


def read():
    with Path(__file__).with_name("caps.jsonl").open() as f:
        for line in f:
            h, r, d = json.loads(line)
            yield tuple(map(tuple, h)), tuple(tuple(map(tuple, t)) for t in r), tuple(d)


@cache
def library():
    if not __debug__:
        raise RuntimeError("enable assertions")
    data = {(): {INITIAL: (0, None)}}
    for tiles in read():
        s, v = validate(tiles)
        for word in product(*(range(1 + min(2, len(r))) for r in tiles[1])):
            d = data.setdefault(word, {})
            if s not in d or d[s][0] < v:
                d[s] = v, tiles
    return data


def offers(g):
    for k in range(1 + min(len(g), LIMIT)):
        for s, (v, tiles) in library().get(g[:k], {}).items():
            yield k, s, v, tiles
