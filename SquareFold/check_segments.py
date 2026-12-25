"""Audit individual schedules and the universal run averaging formula."""

from collections import Counter
from itertools import product
from random import Random
from reflect_runs import runs
from segments import anchors, optimize, draw


def audit(w, stats):
    blocks = runs([i for i, c in enumerate(w) if c == "H"])
    r = len(blocks) // 2
    total = 0
    for s in range(r):
        low12, seq = anchors(blocks, s)
        value, pairs, labels = optimize(len(w), seq)
        walk = draw(len(w), pairs, labels)
        assert 12 * value >= low12, (w, s, seq, labels, value, low12)
        total += low12
        assert len(w) == len(walk) == len(set(walk))

        def dist(i, j):
            x, y = walk[i]
            a, b = walk[j]
            return abs(x - a) + abs(y - b)

        assert all(dist(k - 1, k) == 1 for k in range(1, len(w)))
        edges = set()

        def add(i, j):
            assert w[i] == w[j] == "H" and dist(i, j) == 1
            if abs(i - j) != 1:
                edges.add(tuple(sorted((i, j))))

        for i, j in pairs:
            add(i, j)
        for (i, j), (x, y), c in zip(pairs, pairs[1:], labels):
            if c == "B":
                add(i, x)
                add(j, y)
            if c == "Z":
                add(j, x)
        assert len(edges) == value
        stats["drawings"] += 1
        stats.update(labels)
    z = sum(min(len(x), len(y)) for x in blocks[::2] for y in blocks[1::2])
    h = [0, 0]
    for i in range(len(w) - 1):
        if w[i : i + 2] == "HH":
            h[i % 2] += 1
    assert total == 12 * z + sum(
        3 * (r - k) * (r - k - 1) - 4 * k * (r - k) - 12 * k for k in h
    )
    stats["words"] += 1


def examples():
    rng = Random(151028)
    stats = Counter()

    def encode(g):
        choices = [i for i, x in enumerate(g) if x >= 3]
        if not choices:
            return
        j = rng.choice(choices) + 1
        h = g[j:] + g[:j]
        w = "".join("H" + "P" * (x - 1) for x in h)[:-2]
        audit(w, stats)

    for r in range(1, 5):
        for data in product(((1,), (3,), (2, 1), (2, 3)), repeat=2 * r):
            encode(sum(data, ()))
    for r in [5, 6, 7]:
        for g in product((1, 3), repeat=2 * r):
            encode(g)
    for _ in range(1200):
        g = []
        for _ in range(2 * rng.randint(1, 18)):
            q = rng.choice([1, 1, 1, 1, 2, 2, 3, 5, 8])
            g.extend(2 * rng.randint(1, 5) for _ in range(q - 1))
            g.append(rng.choice([1, 1, 1, 3, 5, 7]))
        encode(g)
    print("geometry", stats)


def boundary():
    residual = []
    for r in range(1, 170):
        cost = 2 * min(
            3 * a * (a - 1) - 4 * (r - a) * a - 12 * (r - a)
            for a in range(r + 1)
        )
        for m in range(max(r, 17), 2 * r + 1):
            for e in [0, 1]:
                if m + e > 2 * r:
                    continue
                z = r * r + (m - r) * (m + e - r)
                goal = (6 * m + 3 + 3 * e + 7) // 8
                if 12 * z + cost <= 12 * r * (goal - 1):
                    residual.append((r, m, e))
    print("unresolved by coarse average", len(residual), "ranges", [
        (min(t), max(t)) for t in zip(*residual)
    ])
    assert all(r < 130 and m <= 177 for r, m, e in residual)


if __name__ == "__main__":
    boundary()
    examples()
