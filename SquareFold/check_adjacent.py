"""Audit two distinct folds, HH-edge counts, and the one-cap selection criterion."""

from collections import Counter
from itertools import product
from random import Random

from adjacent import arms, readings
from check_excess import lists
from check_joined import recount
from sublist import sublist


def edge_check(w, c):
    u = sum(a == b == "H" for a, b in zip(w, w[1:]))
    p = arms(w)
    if not p:
        assert not u
        return
    t = len(p) - 1
    x, y = zip(*p)
    assert x[0] == w.index("H") and x[-1] < y[-1]
    assert x == tuple(i for i in range(x[0], x[-1] + 1, 2) if w[i] == "H")
    assert y == tuple(i for i in range(y[0], y[-1] - 1, -2) if w[i] == "H")
    inner = int(y[-1] == x[-1] + 1)
    M = 0
    N = 0
    for (i, j), (k, l) in zip(p, p[1:]):
        M += sum(w[a:a + 2] == "HH" for a in [*range(i, k), *range(l, j)])
        N += int("HHH" not in (w[i:k + 1], w[l:j + 1]))
    assert u - M + 2 * inner <= 4
    v, z = [len(recount(w, fold)) for fold in readings(w, p)]
    assert v + z >= M + 2 - 2 * inner + 2 * N
    assert 2 * max(v, z) >= u - 2 + 2 * N
    c["pairs of walks"] += 1
    c["unit cap"] += inner
    c["directions unequal"] += v != z
    c["contacts"] += v + z
    c["sharp"] += u >= 4 and 2 * max(v, z) == u - 2


def caps(w, c):
    x, y, gaps = lists(w)
    a, m = len(x), len(y)
    if m < 3:
        return
    u = sum(a == b == "H" for a, b in zip(w, w[1:]))
    U = min(2 * len(s) + sum(i in s for i in [0, len(w) - 1]) for s in (x, y))
    G = (3 * U + 7) // 8
    q = (2 * G + 2) // 3
    slack = 3 * q // 2 - G
    if not slack or not u or (q - 1) * (m + a) + u < m * a:
        return
    if 2 * (q - 1) * (m + a) + u >= 2 * m * a:
        return
    for arm in gaps:
        for i in range(len(arm)):
            if any(sum(1 if e > 2 else -1 for e in (arm * 2)[i:i + j]) > 2
                   for j in range(1, q)):
                return
    n = len(w) + 2 + len(w) % 2
    best = 2
    for i, first in enumerate(x):
        last = x[(i + q - 1) % a]
        rem = sorted(((j - last) % n for j in y if (j - last) % n < (first - last) % n))
        for k in range(len(rem) - q + 1):
            cost = int(rem[k] == 1) + int(rem[k + q - 1] + 1 == (first - last) % n)
            best = min(best, cost)
    assert best <= 1
    assert len(recount(w, sublist(w))) >= G
    c["checked one-cap cases"] += 1
    c["cap needed for q"] += best


def arithmetic():
    cases = 0
    for m in range(17, 10001):
        for e in range(3):
            g = (3 * (2 * m + e) + 7) // 8
            q = (2 * g + 2) // 3
            s = 3 * q // 2 - g
            # At d=4, first HH count not handled by the cap inequality.
            u = (1 + s) * (m * (m + 4) - (q - 1) * (2 * m + 4))
            assert u - 2 >= 2 * g
            cases += 1
    print("arithmetic cases", cases, flush=True)


def main():
    c = Counter()
    arithmetic()
    for n in range(1, 15):
        for s in product("HP", repeat=n):
            w = "".join(s)
            edge_check(w, c)
            if n <= 12:
                caps(w, c)
    print(c, flush=True)
    rng = Random(433198)
    for _ in range(800):
        f = rng.uniform(0.18, 1)
        w = "".join("H" if rng.random() < f else "P" for _ in range(rng.randint(50, 250)))
        edge_check(w, c)
    for _ in range(600):
        h = [0]
        for j in range(rng.randint(24, 60)):
            h.append(h[-1] + rng.choice([1, 1, 1, 1, 1, 2, 2, 2, 3]))
        hs = set(h)
        w = "".join("H" if i in hs else "P" for i in range(h[-1] + 1))
        caps(w, c)
    rng = Random(433321)
    for _ in range(18000):
        h = [rng.randrange(2)]
        for j in range(rng.choice([12, 12, 13, 14, 15, 19, 20, 21, 22])):
            h.append(h[-1] + rng.choice([1, 1, 2, 2, 2, 3, 3]))
        w = "".join("H" if i in h else "P" for i in range(h[-1] + rng.randint(1, 2)))
        caps(w, c)
    print(c)
    assert c["directions unequal"] and c["cap needed for q"]


if __name__ == "__main__":
    main()
