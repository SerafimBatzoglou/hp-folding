"""Reconstruct the two-run proof directly, without the optimizer."""

from itertools import product
from random import Random
from segments import draw
from strip import score
from chain import plan
from reflect_runs import runs


def check(word, run_dp):
    blocks = runs([i for i, c in enumerate(word) if c == "H"])
    assert len(blocks) == 4
    m = min(sum(map(len, blocks[p::2])) for p in (0, 1))
    g = (6 * m + 13) // 8
    assert m >= 17
    if run_dp:
        assert plan(word)[0] >= g
    a = max(blocks, key=len)
    if len(a) >= g - 1:
        first = a[: g - 1]
        second = sorted(
            (
                j for b in blocks for j in b
                if (j - a[0]) % 2 and min(abs(j - first[t]) for t in (0, -1)) > 1
            ),
            key=lambda j: (a[0] - j) % (len(word) + 2 + len(word) % 2),
        )
        pairs = list(zip(first, second))
        assert len(pairs) == g - 1
        steps = ["Z"] + ["L"] * (g - 3)
    else:
        for p in (0, 1):
            trim = len(blocks[p]) + len(blocks[p + 2]) - m
            for i in [p, p + 2]:
                k = min(trim, len(blocks[i]) - 1)
                blocks[i] = blocks[i][k:]
                trim -= k
            assert not trim
        s = next(
            s for s in range(4)
            if len(blocks[s]) >= len(blocks[s - 2])
            and len(blocks[s - 1]) >= len(blocks[s - 3])
        )
        x, y = blocks[s], blocks[s - 1][::-1]
        z, u = blocks[(s + 1) % 4], blocks[s - 2][::-1]
        n = min(len(x), len(y)) - int(len(x) == len(y))
        k = min(len(z), len(u)) - int(len(z) == len(u))
        pairs = list(zip(x[-n:], y[-n:])) + list(zip(z[:k], u[:k]))
        steps = ["L"] * (n - 1)
        if z[0] - x[-1] == y[-1] - u[0] == 1:
            steps += ["P", "Z"] + ["L"] * (k - 2)
        else:
            steps += ["B"] + ["L"] * (k - 1)
    assert all(abs(i - j) >= 3 for i, j in pairs)
    walk = draw(len(word), pairs, steps)
    assert score(word, walk) >= g


def test():
    rng = Random(1149)
    total = 0
    dp = 0
    for m in range(17, 33):
        for x, y in product(range(1, m // 2 + 1), repeat=2):
            sizes = [x, y, m - x, m - y + rng.randrange(5)]
            if total % 2:
                sizes[0], sizes[2] = sizes[2], sizes[0]
            w = []
            for t in sizes:
                w.extend("H" + "P" * rng.choice((1, 3, 7)) for _ in range(t - 1))
                w.append("H" + "P" * rng.choice((0, 0, 2, 6)))
            use = total % 59 == 0
            check("".join(w), use)
            total += 1
            dp += int(use)
    print("direct words", total, "optimizer checks", dp)


if __name__ == "__main__":
    test()
