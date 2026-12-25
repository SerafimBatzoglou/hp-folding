"""Verify arbitrary arm gap lists and full words separately."""

from collections import Counter
from itertools import product
from random import Random
from stagger import applicable, schedule, route, stagger
from sparse import plans, realize, ceiling
from strip import score


def patterns(n):
    for x in product("SLR", repeat=n):
        if all(x[i] != "S" or "R" in (x[i - 1], x[i + 1]) for i in range(1, n - 1)):
            yield x


def exercise(a, b, rand=None):
    def gap(t):
        if t == "S":
            return 2, 0
        if t == "L":
            return (2 * rand.randint(2, 24) if rand else 4), 0
        u, v = (2 * rand.randint(1, 20) + 1 for _ in range(2)) if rand else (3, 3)
        return u + v, u

    left = right = "H"
    gaps = []

    def block(d, u):
        return "".join("H" if i == u or i == d else "P" for i in range(1, d + 1))

    for x, y in zip(a, b):
        d, u = gap(x)
        e, v = gap(y)
        left += block(d, u)
        right += block(e, v)
        gaps.append((d, e, u, v))
    w = left + "PP" + right[::-1]
    ops = list(route(gaps))
    pairs = [(0, len(w) - 1)]
    for op in ops:
        i, j = pairs[-1]
        pairs.append((i + len(op.left), j - len(op.right)))
    assert all(w[i] == w[j] == "H" for i, j in pairs)
    z = score(w, realize(len(w), pairs, ops))
    assert z >= 3 * len(pairs) // 2
    return sum(op.kind.upper() in ("U", "V") for op in ops)


def test():
    stats = Counter()
    for n in range(1, 7):
        for a, b in product(patterns(n), repeat=2):
            stats["lists"] += 1
            stats["detours on switches"] += exercise(a, b)
    print(stats, flush=True)
    rng = Random(1405)
    for _ in range(1000):

        def sample():
            x = rng.choices("SLR", k=32)
            for i in range(1, len(x) - 1):
                if x[i] == "S" and not "R" in (x[i - 1], x[i + 1]):
                    x[i] = "R"
            return x

        exercise(sample(), sample(), rng)
    print("1000 longer arm tests")
    words = lists = 0
    for n in range(1, 10):
        for gaps in product([2, 3, 4], repeat=n - 1):
            w = "H" + "".join("P" * (d - 1) + "H" for d in gaps)
            if not applicable(w):
                continue
            words += 1
            v = score(w, stagger(w))
            assert 8 * v >= 3 * min(ceiling(w), w[::2].count("H") * w[1::2].count("H"))
            for p, low in plans([i for i, c in enumerate(w) if c == "H"]):
                q, ops = schedule(w, p)
                assert score(w, realize(len(w), q, ops)) >= low
                lists += 1
    print(words, "complete words", lists, "ordered selections")


if __name__ == "__main__":
    test()
