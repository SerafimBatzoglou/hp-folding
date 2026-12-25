"""Exhaustive transitions, independent nesting search and contact-level checks."""

from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random
from capacity import match
from strip import score
from turns import draw, plan, step


def distance(a, b):
    return abs(a[0] - b[0]) + abs(a[1] - b[1])


def check_moves(stats):
    for vertical, change in product((False, True), repeat=2):
        for d, e in product(range(3 if change else 4, 106, 2),
                            range(3 if change else 2, 106, 2)):
            x, y = step(vertical, change, d, e)
            assert len(x) == d and len(y) == e + 2
            start = [(0, 0), (0, 1) if vertical else (1, 0)]
            assert len(set(start + x + y)) == d + e + 4
            for t, arm in enumerate((x, y)):
                assert all(distance(a, b) == 1
                           for a, b in zip([start[t ^ change]] + arm, arm))
            assert distance(x[-1], y[-3]) == distance(x[-1], y[-1]) == 1
            for i, j in x + y:
                assert j > int(vertical) or (j >= 0 and i > int(not vertical))
            a, b = x[-1]
            if vertical ^ change:
                assert y[-1] == (a, b + 1)
                assert all(j <= b + 1 and (j < b or i <= a) for i, j in start + x + y)
            else:
                assert y[-1] == (a + 1, b)
                assert all(j <= b and (j < b or i <= a + 1) for i, j in start + x + y)
            stats["moves"] += 1


def direct(word, p):
    # Enumerate triples of actual H indices. No interval range queries.
    n = len(word) + 2 + len(word) % 2
    hs = [i for i, c in enumerate(word) if c == "H"]
    triples = []
    for x in hs:
        if x % 2 != p:
            continue
        for y in hs:
            if y % 2 == p:
                continue
            for s in (-1, 1):
                z = (y - 2 * s) % n
                if z not in hs or s * (y - x) % n < 5:
                    continue
                triples.append((x, y, z) if s == 1 else (y, x, z))

    @lru_cache(None)
    def take(a, b, z):
        l, r = (a, z) if a % 2 == p else (z, b)
        best = 1
        for i, j, k in triples:
            left, right = (i - l) % n, (r - j) % n
            if left + (j - i) % n + right != (r - l) % n:
                continue
            if left < (4 if l % 2 == i % 2 == p else 2):
                continue
            if right < (4 if r % 2 == j % 2 == p else 2):
                continue
            best = max(best, 1 + take(i, j, k))
        return best

    return max((take(*t) for t in triples if (t[0] - t[1]) % n >= 3), default=0)


def audit(w, p, small, stats):
    seq = plan(w, p)
    if small:
        assert len(seq) == direct(w, p), (w, p, seq)
        stats["direct"] += 1
    walk = draw(w, seq)
    assert score(w, walk) >= 2 * len(seq)
    used = set()
    for left, x, y in seq:
        z = y - 2 if left else y + 2
        assert 0 <= z < len(w)
        for k in (x, y, z):
            assert w[k] == "H" and k not in used
            used.add(k)
        assert x % 2 == p
        for t in (y, z):
            assert abs(x - t) >= 3 and distance(walk[x], walk[t]) == 1
    stats["walks"] += 1
    stats["promises"] += 2 * len(seq)
    stats["switches"] += sum(u[0] != v[0] for u, v in zip(seq, seq[1:]))
    return len(seq)


def test():
    counts = Counter()
    check_moves(counts)
    for n in range(11):
        for w in product("HP", repeat=n):
            for p in (0, 1):
                audit("".join(w), p, True, counts)
    rng = Random(771)
    for i in range(400):
        w = "".join(rng.choices("HP", k=rng.randint(6, 17 if i < 160 else 80)))
        for p in (0, 1):
            audit(w, p, i < 160, counts)
    for trial in range(800):
        # X = one H, Y = two H's at distance two. Adjacent Y blocks
        # may be joined at any even distance >= 2.
        m = rng.randrange(2, 29, 2)
        chunks = list("X" * m + "Y" * (m // 2))
        rng.shuffle(chunks)
        if trial % 2:
            chunks.sort()
            for _ in range(5):
                i, j = sorted(rng.sample(range(len(chunks)), 2))
                chunks[i:j] = reversed(chunks[i:j])
        h = []
        for j, char in enumerate(chunks):
            if not j:
                h.append(rng.randrange(6))
            else:
                same = chunks[j - 1] == char
                base = (4 if char == "X" else 2) if same else 3
                h.append(h[-1] + base + 2 * rng.choice([0, 0, 0, 1, 8]))
            if char == "Y":
                h.append(h[-1] + 2)
        p = h[0] % 2 ^ int(chunks[0] == "Y")
        w = "".join("H" if i in h else "P" for i in range(h[-1] + 1 + rng.randrange(4)))
        units = audit(w, p, m <= 8, counts)
        assert 2 * units == len(match(h, p))
        counts["scaling"] += 1
        runs = sum(chunks[i - 1] == "X" and t == "Y" for i, t in enumerate(chunks))
        if runs <= 7:
            assert 16 * units >= 6 * m + 3, (m, units, w)
            counts["seven"] += 1
    print(counts)


if __name__ == "__main__":
    test()
