"""Check the stronger asymptotic lower bound in RATE.md."""

from collections import defaultdict
from strip_cover import actions, seeds, covers, unpack
from strip import pending
from deep import moves
from catalog import states


def advance(key, vec, fourth):
    prev, flags = key
    w = flags + (fourth,)
    out = [dict(row) for row in vec[1:]] + [{}]
    price = 0
    for i, x in enumerate(w):
        price += (24 if prev == 0 else 18) if x == 0 else (5 if x == 1 else -1)
        prev = x
        for s, r in vec[0]:
            for p, v in actions(s, w[: i + 1], moves):
                out[i][p] = max(out[i].get(p, -1000), r + 19 * v - price)
    return (int(w[0] != 0), w[1:]), tuple(
        tuple(sorted((s, min(22, v)) for s, v in row.items() if v >= -76))
        for row in out
    )


def generate():
    groups = defaultdict(list)
    work = list(seeds())
    for key, vec in work:
        for t in range(3):
            k, a = advance(key, vec, t)
            if any(covers(a, b) for b in groups[k]):
                continue
            groups[k] = [b for b in groups[k] if not covers(b, a)]
            groups[k].append(a)
            work.append((k, a))
    return [(k, a) for k in groups for a in groups[k]]


def verify(entries):
    allstates = list(seeds()) + entries
    bykey = defaultdict(list)
    for k, a in allstates:
        bykey[k].append(unpack(a))
    worst = 0
    for (prev, flags), vec in allstates:
        data = unpack(vec)
        assert len(data) == sum(map(len, vec))
        worst = min(worst, max(r - 19 * pending(s) for s, r in vec[0]))
        for t in range(3):
            w = flags + (t,)
            new = {(i - 1, s): r for (i, s), r in data.items() if i}
            for s, r in vec[0]:
                for k in range(1, 5):
                    u = w[:k]
                    runs = sum(x != 0 and y == 0 for x, y in zip((prev,) + u, u))
                    for p, v, _, _ in moves(s, u):
                        value = (
                            r
                            + 19 * (v + k - u.count(0))
                            - 6 * (4 * k - runs - u.count(2))
                        )
                        coord = (k - 1, p)
                        if coord not in new or value > new[coord]:
                            new[coord] = value
            key = (int(w[0] != 0), w[1:])
            assert any(
                all(i in new and new[i] >= r for i, r in a.items()) for a in bykey[key]
            )
    assert worst >= -38
    print(
        len(entries),
        "entries plus",
        len(allstates) - len(entries),
        "seeds,",
        3 * len(allstates),
        "inclusions, minimum",
        worst,
    )


def period_bound():
    """Find and directly check a potential on the periodic strip graph."""
    flags = tuple("0SL".index(x) for x in "000LLL0000000LSL")
    assert len(flags) == 16
    edges = []
    for i in range(16):
        for j, s in enumerate(states):
            for k in range(1, 5):
                w = (flags + flags)[i : i + k]
                for t, r, _, _ in moves(s, w):
                    gain = r + k - w.count(0)
                    edges.append(
                        (
                            36 * i + j,
                            36 * ((i + k) % 16) + states.index(t),
                            16 * gain - 18 * k,
                        )
                    )
    v = [0] * (16 * 36)
    for _ in range(len(v)):
        new = v.copy()
        for a, b, pay in edges:
            new[b] = max(new[b], v[a] + pay)
        if new == v:
            break
        v = new
    assert all(v[b] >= v[a] + pay for a, b, pay in edges)
    assert min(v) == 0 and max(v) == 56
    print(len(v), "vertices,", len(edges), "edges, potential range", min(v), max(v))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    period_bound()
    verify(generate())
