"""Check the local table directly on physical words and recompute its average."""

from collections import Counter
from itertools import product
from random import Random
from check_two import A, START, END
from reflect_runs import runs
from two_runs import draw, slots, optimize, reduce_runs


def audit(w, blocks, stats):
    r = len(blocks) // 2
    length = [len(x) - 1 for x in blocks]
    marks = [int(blocks[i - 1][-1] + 1 == a[0]) for i, a in enumerate(blocks)]
    total = 0
    for s in range(2 * r):
        bound = 0
        for k in range(r):
            i, j = (s + k) % (2 * r), s - k - 1
            t = 2 * length[i] + length[j]
            p = 2 * marks[i] + marks[(j + 1) % (2 * r)]
            bound += 4 * (1 + int(t == 3)) + A[t][p]
            if k == 0:
                bound += START[t][marks[s]]
            if k == r - 1:
                bound += END[t][marks[(s + r) % (2 * r)]]
        total += bound
        value, pairs, labels = optimize(len(w), slots(blocks, s))
        assert 4 * value >= bound, (w, s, value, bound)
        walk = draw(len(w), pairs, labels)
        assert len(w) == len(walk) == len(set(walk))

        def dist(i, j):
            a, b = walk[i]
            x, y = walk[j]
            return abs(a - x) + abs(b - y)

        assert all(dist(i - 1, i) == 1 for i in range(1, len(w)))
        credited = set()

        def add(i, j):
            assert dist(i, j) == 1 and w[i] == w[j] == "H"
            if abs(i - j) > 1:
                credited.add(tuple(sorted((i, j))))

        for i, j in pairs:
            add(i, j)
        for (i, j), (x, y), mode in zip(pairs, pairs[1:], labels):
            if mode == "B":
                add(i, x)
                add(j, y)
            elif mode == "Z":
                add(x, j)
        assert len(credited) == value
        stats["drawings"] += 1
        stats.update(labels)

    # Recompute the Cartesian product of boundary counts, including the
    # exact numbers of adjacent double runs for the two end corrections.
    predicted = 0
    for parity in (0, 1):
        indices = range(parity, 2 * r, 2)
        before = [i - 1 for i in indices]
        a = sum(length[i] for i in indices)
        b = sum(length[i] for i in before)
        p = sum(marks[i] for i in indices)
        c = sum(marks[i] * length[i] for i in indices)
        d = sum(marks[i] * length[i - 1] for i in indices)
        x, y = r - a - p + c, r - b - p + d
        u, v, f, h = p - c, p - d, a - c, b - d
        weight = (
            2 * x * y - x * v - y * u
            + 2 * (x * b + a * y) - u * h - v * f + u * d + v * c
            + 3 * f * h - 2 * (f * d + c * h) + c * d
        )
        z, t = [
            sum(length[i] * length[i - 1] for i in indices if marks[i] == flag)
            for flag in (0, 1)
        ]
        assert z >= max(0, f + h - r + p) and t <= min(c, d)
        ends = -2 * (r - p) + 2 * z - 8 * p + 4 * (c + d) - 6 * t
        predicted += 4 * (r * r + a * b) + weight + ends
    assert total == predicted
    stats["words"] += 1


def check():
    rng = Random(145)
    stats = Counter()

    def one(data, trim):
        gaps = []
        for size, unit in data:
            if size == 2:
                gaps.append(2 * rng.randint(1, 5) if trim else 2)
            gaps.append(1 if unit else 3 + 2 * rng.randint(0, 5))
        choices = [i for i, x in enumerate(gaps) if x >= 3]
        if not choices:
            if 2 not in gaps:
                return
            gaps[gaps.index(2)] = 4
            choices = [gaps.index(4)]
        k = rng.choice(choices) + 1
        gaps = gaps[k:] + gaps[:k]
        v = "".join("H" + "P" * (d - 1) for d in gaps)
        w = v[: -rng.randint(2, min(3, gaps[-1] - 1))]
        blocks = runs([i for i, x in enumerate(w) if x == "H"])
        if trim:
            blocks = reduce_runs(blocks)
        audit(w, blocks, stats)

    for r in (2, 3, 4):
        for data in product(((1, 0), (1, 1), (2, 0), (2, 1)), repeat=2 * r):
            one(data, False)
    for _ in range(400):
        one([(rng.randint(1, 2), rng.randint(0, 1)) for _ in range(2 * rng.randint(5, 22))], True)
    print(stats)


if __name__ == "__main__":
    check()
