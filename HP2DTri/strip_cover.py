"""Generate and check the finite coverage invariant for STRIP.md."""

from collections import defaultdict
from functools import cache
from itertools import product
from strip import moves, INITIAL, pending


def demand(prev, x):
    return 2 + 10 * (x == 0) - 3 * (x == 2) - 3 * (x == 0 and prev != 0)


@cache
def key_pair(s, options):
    return tuple(sorted(s)) if options is moves else s


@cache
def actions(s, gaps, options=moves):
    offer = {}
    for t, v, _, _ in options(s, gaps):
        p = key_pair(t, options)
        offer[p] = max(offer.get(p, -1), v)
    return tuple(offer.items())


def advance(key, vec, t, options, scale, extra, ceiling, floor):
    prev, flags = key
    w = flags + (t,)
    out = [dict(row) for row in vec[1:]] + [{}]
    charge = 0
    for i, x in enumerate(w):
        charge += scale * demand(prev, x) + extra
        prev = x
        for s, r in vec[0]:
            for p, v in actions(s, w[: i + 1], options):
                out[i][p] = max(out[i].get(p, -1000), r + 10 * scale * v - charge)
    new = tuple(
        tuple(sorted((s, min(ceiling, v)) for s, v in row.items() if v >= floor))
        for row in out
    )
    return (min(1, w[0]), w[1:]), new


def seeds():
    for letters in product(range(3), repeat=3):
        yield (1, letters), (((INITIAL, 0),), (), (), ())


def covers(high, low):
    return all(
        all(d.get(p, -1000) >= v for p, v in e)
        for r, e in zip(high, low)
        for d in [dict(r)]
    )


def generate(options=moves, scale=1, extra=0, ceiling=0, floor=-35):
    groups = defaultdict(list)
    work = list(seeds())
    for key, vec in work:
        for t in range(3):
            k, a = advance(key, vec, t, options, scale, extra, ceiling, floor)
            if any(covers(a, b) for b in groups[k]):
                continue
            groups[k] = [b for b in groups[k] if not covers(b, a)]
            groups[k].append(a)
            work.append((k, a))
    return [(k, a) for k in groups for a in groups[k]]


def unpack(v):
    return {(i, s): r for i, row in enumerate(v) for s, r in row}


def verify(entries, options=moves, scale=1, extra=0, bound=-19):
    """Check the final inequalities directly, without clipping or dominance search."""
    allstates = entries + list(seeds())
    bykey = defaultdict(list)
    for k, a in allstates:
        bykey[k].append(unpack(a))
    worst = 0
    for (prev, flags), v in allstates:
        data = unpack(v)
        assert len(data) == sum(map(len, v))
        worst = min(worst, max(r - 10 * scale * pending(p) for p, r in v[0]))
        for t in range(3):
            w = flags + (t,)
            new = {(i - 1, s): r for (i, s), r in data.items() if i}
            for (i, s), r in data.items():
                if i:
                    continue
                for k in range(1, 5):
                    u = w[:k]
                    # Count starts of zero runs in the part, including its left boundary.
                    cost = (
                        2 * k
                        + 10 * u.count(0)
                        - 3 * u.count(2)
                        - 3 * sum(a != 0 and b == 0 for a, b in zip((prev,) + u, u))
                    )
                    for nxt, vv, _, _ in options(s, u):
                        dest = (k - 1, key_pair(nxt, options))
                        new[dest] = max(
                            new.get(dest, -1000),
                            r + scale * (10 * vv - cost) - extra * k,
                        )
            key = (int(w[0] != 0), w[1:])
            assert any(
                all(i in new and new[i] >= r for i, r in u.items()) for u in bykey[key]
            )
    assert worst >= bound
    print(
        len(entries),
        "entries plus",
        len(allstates) - len(entries),
        "seeds",
        3 * len(allstates),
        "inclusions, minimum",
        worst,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    verify(generate())
