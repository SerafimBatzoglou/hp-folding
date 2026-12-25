"""An exact 3/8 guarantee when every successive H pair is >=3 steps apart."""

from strip import cap, link, score, switch, zig, reflect
from star import star


def ceiling(word):
    return (
        min(
            2 * word[p::2].count("H")
            + sum(1 for i in (0, len(word) - 1) if i % 2 == p and word[i] == "H")
            for p in (0, 1)
        )
        if word
        else 0
    )


def groups(values, wanted):
    """List the wanted positions and one representative in each occupied gap."""
    chosen = []
    gaps = {}
    for i in values:
        if i % 2 == wanted:
            chosen.append(i)
        else:
            gaps[len(chosen)] = i
    return chosen, gaps


def half_pairs(hs):
    """Here hs has equally many indices of each parity, in circular order."""
    m = len(hs) // 2
    ring = hs * 2
    for t in range(2 * m):
        left = ring[t : t + m]
        right = ring[t + m : t + 2 * m][::-1]
        for p in (0, 1):
            x, a = groups(left, p)
            y, b = groups(right, 1 - p)
            q = len(x)
            if q * 2 < m:
                continue
            assert q == len(y)
            yield list(zip(x, y)), 3 * q // 2
            for j in a.keys() & b.keys():
                u = x[:j] + [a[j]] + x[j:]
                v = y[:j] + [b[j]] + y[j:]
                yield list(zip(u, v)), 3 * j // 2 + 1 + 3 * (q - j) // 2


def plans(hs):
    sizes = [sum(i % 2 == p for i in hs) for p in [0, 1]]
    m = min(sizes)
    if not m:
        return
    p = sizes.index(max(sizes))
    if sizes[p] > m and m % 2 == 0:
        k = m // 2 + 1
        for j, h in enumerate(hs):
            if h % 2 != p:
                continue
            u = hs[j:] + hs[:j]
            a = [v for v in u if v % 2 == p][:k]
            b = [v for v in reversed(u) if v % 2 != p][:k]
            if u.index(a[-1]) < u.index(b[-1]):
                yield list(zip(a, b)), 3 * k // 2
                break
    keep = set(i for i in hs if i % 2 != p)
    keep.update([v for v in hs if v % 2 == p][:m])
    yield from half_pairs([v for v in hs if v in keep])


def realize(n, pairs, schedule=None):
    """Pair positions run inwards from both sides of a circular cut."""
    N = n + 2 + n % 2
    out = [None] * N
    i, j = pairs[0]
    out[i] = (0, 0)
    for t, (x, y) in enumerate(cap((i - j) % N), 1):
        out[(i - t) % N] = (x, -y)
    X = Y = 0
    free = True
    for step, (a, b) in enumerate(pairs[1:]):
        d, e = (a - i) % N, (j - b) % N
        assert d % 2 == e % 2
        if schedule is not None:
            code = schedule[step]
            if hasattr(code, "left"):
                move = code
                assert (len(move.left), len(move.right)) == (d, e)
            elif code == "Z":
                move = zig(d, e)
            elif code == "z":
                move = reflect(zig(e, d))
            elif code == "P":
                move = switch(d, e)
            else:
                assert code == "L"
                move = link(d, e, 0)
        elif d % 2:
            move = switch(d, e)
            free = True
        elif free:
            move = zig(d, e)
            free = False
        else:
            move = link(d, e, 0)
            free = True
        for t, (x, y) in enumerate(move.left, 1):
            out[(i + t) % N] = (X + x, Y + y)
        for t, (x, y) in enumerate(move.right, 1):
            out[(j - t) % N] = (X + x, Y + y)
        X, Y = out[a]
        i, j = a, b
    for t, (x, y) in enumerate(cap((j - i) % N), 1):
        out[(i + t) % N] = (X + x, Y + y)
    return out[:n]


def sparse(word):
    hs = [i for i, c in enumerate(word) if c == "H"]
    assert all(y - x >= 3 for x, y in zip(hs, hs[1:]))
    if not ceiling(word):
        return [(i, 0) for i in range(len(word))]
    pairs, low = max(plans(hs), key=lambda x: x[1])
    v = realize(len(word), pairs)
    assert score(word, v) >= low
    return max((v, star(word)), key=lambda x: score(word, x))
