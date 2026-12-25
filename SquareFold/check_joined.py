"""Recount the endpoint contact and the matching guarantees from coordinates."""

from collections import Counter
from random import Random

from check_balance import optimal
from pivot import joined, candidate


def adjacent(z, w):
    return abs(z[0] - w[0]) + abs(z[1] - w[1]) == 1


def recount(w, v):
    assert len(v) == len(w) == len(set(v))
    assert all(adjacent(a, b) for a, b in zip(v, v[1:]))
    h = [i for i, a in enumerate(w) if a == "H"]
    return {(i, j) for i in h for j in h if j > i + 1 and adjacent(v[i], v[j])}


def check(w, h, p, c, balanced=False):
    n = len(w)
    x = {i for i in h if i % 2 == p}
    y = set(h) - x
    assert all(i + 2 not in x for i in x)
    assert all(i + 1 not in h and 2 <= i <= n - 3 for i in h)
    t = "".join("XX" if i in x else "Y" for i in h)
    f = optimal(t)
    iso = sum({i - 2, i + 2}.isdisjoint(y) for i in y)
    cost = sum(i + 4 in x for i in x) + sum({j - 3, j + 3} <= x for j in y)
    v = joined(w, h, p)
    pairs = recount(w, v)
    assert (0, n - 1) in pairs
    inside = sum(i in h and j in h for i, j in pairs)
    assert inside >= f - min(cost, iso)
    c["walks"] += 1
    c["inner contacts"] += inside
    c["positive losses"] += int(inside < f)
    if balanced:
        assert len(x) == len(y) and len(x) % 4 == 0 and not cost
        assert x | y == {i for i in range(1, n - 1) if w[i] == "H"}
        m = len(x) + 1
        assert 8 * len(pairs) >= 3 * (2 * m + 1)
        assert 8 * len(recount(w, candidate(w))) >= 3 * (2 * m + 1)
        c["endpoint cases"] += 1


def main():
    c = Counter()
    for n in range(4, 23, 2):
        def rec(h, start):
            w = "".join("H" if i in h or i in {0, 1, n - 2, n - 1} else "P"
                        for i in range(n))
            for p in (0, 1):
                if all(i % 2 != p or i + 2 not in h for i in h):
                    check(w, h, p, c)
            for j in range(start, n - 2):
                rec(h + [j], j + 2)
        rec([], 2)
    print(c, flush=True)
    rng = Random(373773)
    for k in range(500):
        a = 4 * rng.randint(1, 13)
        p = k % 2
        tail = list("X" * a + "Y" * a)
        rng.shuffle(tail)
        labels = ["XY"[p]] + tail + ["YX"[p]]
        v = [0]
        for l, r in zip(labels, labels[1:]):
            if l == r:
                gap = 6 if r == "X" else 2
            else:
                gap = 5 if len(v) >= 2 and v[-1] - v[-2] == 3 else 3
            if l == r == "Y" and len(v) in {1, 2 * a + 1}:
                gap = 4
            v.append(v[-1] + gap + 2 * rng.choice([0, 0, 0, 2, 9]))
        n = v[-1] + 1
        assert n % 2 == 0
        hs = set(v)
        w = "".join("H" if i in hs else "P" for i in range(n))
        check(w, v[1:-1], p, c, True)
    for k in range(400):
        h = [2]
        for _ in range(40):
            h.append(h[-1] + rng.choice([3, 3, 4, 5, 6]))
        n = h[-1] + 3 + (h[-1] + 3) % 2
        hs = set(h) | {0, 1, n - 2, n - 1}
        w = "".join("H" if i in hs else "P" for i in range(n))
        check(w, h, k % 2, c)
    assert c["positive losses"]
    print(c)


if __name__ == "__main__":
    main()
