"""Linear-time HH-edge bound. Draw only height-two rises, in both readings."""

from ledger import draw
from sparse import realize
from strip import score


def arms(w):
    h = [i for i, c in enumerate(w) if c == "H"]
    if not h:
        return []
    x = h[0] % 2
    cut = sum(i % 2 != x for i in h)
    l = [i for i in h[:cut] if i % 2 == x]
    r = [i for i in reversed(h[cut:]) if i % 2 != x]
    assert len(l) == len(r)
    return list(zip(l, r))


def readings(w, p):
    n = len(w) + 2 + len(w) % 2
    for seq in (p, [(j, i) for i, j in reversed(p)]):
        moves = [draw((k - i) % n, (j - l) % n, 3)
                 for (i, j), (k, l) in zip(seq, seq[1:])]
        yield realize(len(w), seq, moves)


def adjacent(w):
    p = arms(w)
    if not p:
        return [(i, 0) for i in range(len(w))]
    v = max(readings(w, p), key=lambda wlk: score(w, wlk))
    assert 2 * score(w, v) >= sum(a == b == "H" for a, b in zip(w, w[1:])) - 2
    return v
