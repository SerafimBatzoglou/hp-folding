"""Check local inequalities, physical realization and the circular optimization."""

from itertools import combinations, product
from random import Random
from offset import block, grouping, balanced, offset, arms, rebuild
from strip import score


def local():
    labels = "LL LR LS RL RR RS SL SR SS".split()
    table = [
        [1, 1, 0, 1, 2, 0, 0, 0, 1],
        [1, 2, 1, 2, 3, 1, 1, 1, 1],
        [1, 2, 0, 1, 2, 0, 1, 1, 1],
        [1, 2, 1, 2, 3, 1, 1, 1, 1],
        [2, 3, 2, 3, 4, 2, 2, 2, 2],
        [1, 2, 0, 1, 2, 0, 1, 2, 1],
        [1, 1, 1, 2, 2, 1, 0, 0, 1],
        [1, 1, 1, 2, 2, 2, 0, 0, 1],
        [1, 2, 1, 2, 2, 1, 1, 1, 1],
    ]
    for i, t in enumerate(labels):
        edge = sum(grouping([t], p)[0] for p in (0, 1))
        assert edge >= 1
        for j, u in enumerate(labels):
            assert table[i][j] == block(t, u)[0]
            z = sum(set(pair) == {"S", "R"} for pair in zip(t, u))
            assert table[i][j] + table[j][i] >= 2 - t.count("S") - u.count("S") + 2 * z
    print("81 ordered two-step cases and 9 boundaries")


def walk(a, b, rng=None):
    data = []
    for row in [a, b]:
        s = "H"
        pos = [0]
        for t in row:
            if t == "S":
                s += "PH"
            if t == "L":
                s += "P" * (3 if not rng else 2 * rng.randint(2, 19) - 1) + "H"
            if t == "R":
                for _ in range(2):
                    s += "P" * (2 if not rng else 2 * rng.randint(1, 21)) + "H"
            pos.append(len(s) - 1)
        data.append((s, pos))
    (s, x), (t, y) = data
    w = s + "PP" + t[::-1]
    pairs = [(i, len(w) - j - 1) for i, j in zip(x, y)]
    low, plan = arms(w + "P" * (2 + len(w) % 2), pairs)
    assert score(w, rebuild(len(w), plan)) >= low


def independent_value(circle, v):
    x = sorted(v)
    gap = []
    n = len(circle)
    for i, j in zip(x, x[1:] + x[:1]):
        span = (j - i) % n or n
        if span == 2:
            gap.append("S")
        elif any(circle[(i + k) % n] == "H" for k in range(3, span - 2, 2)):
            gap.append("R")
        else:
            gap.append("L")
    return sum(
        (gap[i - 1] == "R") + (gap[(i + 1) % len(gap)] == "R") - 1
        for i, t in enumerate(gap)
        if t == "S"
    )


def whole(w, brute):
    circle = w + "P" * (2 + len(w) % 2)
    seq, pay = balanced(circle)
    m = len(seq) // 2
    if brute:
        x, y = sorted(
            ([i for i, c in enumerate(w) if c == "H" and i % 2 == p] for p in [0, 1]),
            key=len,
        )
        assert m == len(x)
        assert pay == independent_value(circle, x) + max(
            independent_value(circle, z) for z in combinations(y, m)
        )
    z = score(w, offset(w))
    assert 4 * z >= 3 * m + pay - 6 - 2 * int("HH" in w)


def run():
    local()
    count = 0
    for n in range(1, 6):
        for a, b in product(product("SLR", repeat=n), repeat=2):
            walk(a, b)
            count += 1
    rng = Random(681)
    for _ in range(1000):
        walk(rng.choices("SLR", k=30), rng.choices("SLR", k=30), rng)
    print(count, "arm pairs plus 1000 variable-length cases")
    for n in range(13):
        for word in product("HP", repeat=n):
            whole("".join(word), True)
    for _ in range(1000):
        whole("".join(rng.choices("HP", k=rng.randint(13, 95))), False)
    print("8191 words checked exhaustively and 1000 random words")


if __name__ == "__main__":
    run()
