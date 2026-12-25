"""Boundary search and independent drawing tests for MIXED_RUNS.md."""

from collections import Counter
from itertools import product
from random import Random
from subprocess import check_output
from check_nine import parts, perms
from mixed_runs import draw, plan
from reflect_runs import runs


def boundary():
    checked = Counter()
    slack = Counter()
    batch = []

    def flush():
        if not batch:
            return
        out = check_output(
            [".scratch/univ", "probe"],
            input="".join(s + "\n" for _, s in batch),
            text=True,
        ).splitlines()
        assert len(out) == len(batch)
        for v, (g, s) in zip(out, batch):
            assert int(v) >= g, (v, g, s)
            slack[int(v) - g] += 1
        batch.clear()

    for r in range(1, 12):
        for m in range(max(2 * r, 17), 8 * r + 1):
            for e in range(2):
                if m + e > 8 * r:
                    continue
                goal = (6 * m + 3 + 3 * e + 7) // 8
                bonus = r * r - 2 * ((r + 1) ** 2 // 4)

                def enough(z):
                    return z + bonus > r * (goal - 1)

                def extreme(t):
                    return [2 + min(6, max(0, t - 2 * r - 6 * i)) for i in range(r)]

                low = sum(min(a, b) for a in extreme(m) for b in extreme(m + e))
                if enough(low):
                    continue
                # Enumerate lengths minus one in [1,7] with a fixed sum.
                for x, y in product(parts(r, m - r, 7), parts(r, m + e - r, 7)):
                    z = sum(1 + min(a, b) for a in x for b in y)
                    assert z >= low
                    if enough(z):
                        continue
                    for X in perms(x):
                        if any(X < X[k:] + X[:k] for k in range(1, r)):
                            continue
                        for Y in perms(y):
                            # '?' marks all changes of color. Begin just before X0.
                            gaps = "".join("?" + "0" * a for pair in zip(X, Y) for a in pair)
                            assert len(gaps) == 2 * m + e
                            batch.append((goal, gaps))
                            checked[r, m, e] += 1
                            if len(batch) >= 2048:
                                flush()
    flush()
    print("residual orders", sum(checked.values()), sorted(checked.items()))
    print("slack", sorted(slack.items()))


def audit(word, stats):
    blocks = runs([i for i, x in enumerate(word) if x == "H"])
    r = len(blocks) // 2
    total = 0
    marks = [int(a[0] == blocks[i - 1][-1] + 1) for i, a in enumerate(blocks)]
    for cut in range(r):
        value, pairs, labels = plan(blocks, cut)
        walk = draw(len(word), pairs, labels)
        assert len(word) == len(walk) == len(set(walk))

        def dist(i, j):
            x, y = walk[i]
            u, v = walk[j]
            return abs(x - u) + abs(y - v)

        assert all(dist(i, i + 1) == 1 for i in range(len(word) - 1))
        paid = set()

        def count(i, j):
            assert word[i] == word[j] == "H" and dist(i, j) == 1
            if abs(i - j) > 1:
                paid.add(tuple(sorted((i, j))))

        for i, j in pairs:
            count(i, j)
        for (i, j), (x, y), c in zip(pairs, pairs[1:], labels):
            if c == "Z":
                count(j, x)
            if c == "B":
                count(i, x)
                count(j, y)
        assert len(paid) == value
        total += value
        stats.update(labels)
        stats["folds"] += 1
    z = sum(min(len(a), len(b)) for a in blocks[::2] for b in blocks[1::2])
    cost = sum(t * (r + 1 - t) for t in (sum(marks[::2]), sum(marks[1::2])))
    assert total == z + r * r - cost
    stats["words"] += 1


def examples():
    stats = Counter()
    rng = Random(3431)

    def make(gaps):
        # Any spacing >= 3 can be the seam, including a within-run spacing.
        ids = [i for i, d in enumerate(gaps) if d >= 3]
        if not ids:
            return
        k = rng.choice(ids) + 1
        gaps = gaps[k:] + gaps[:k]
        t = "".join("H" + "P" * (d - 1) for d in gaps)
        pad = rng.randint(2, min(3, gaps[-1] - 1))
        w = t[:-pad]
        offset = rng.randrange(gaps[-1] - pad)
        if offset:
            w = w[-offset:] + w[:-offset]
        audit(w, stats)

    options = [
        internal + (boundary,)
        for n in (1, 2)
        for internal in product((2, 4), repeat=n)
        for boundary in (1, 3)
    ]
    for r in [1, 2]:
        for data in product(options, repeat=2 * r):
            make(sum(data, ()))
    for r in [3, 4]:
        for data in product(((2, 1), (4, 1), (2, 3), (4, 3)), repeat=2 * r):
            make(sum(data, ()))
    for _ in range(450):
        g = []
        for _ in range(2 * rng.randint(3, 16)):
            g.extend(2 * rng.randint(1, 4) for _ in range(rng.randint(1, 10)))
            g.append(rng.choice([1, 1, 1, 3, 5, 9]))
        make(g)
    print("drawings", stats)


if __name__ == "__main__":
    boundary()
    examples()
