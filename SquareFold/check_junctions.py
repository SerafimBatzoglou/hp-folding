"""Check the overlap calculation separately from the cyclic matching bound."""

from collections import Counter
from itertools import product, groupby
from random import Random
from junctions import bonus, bound, guaranteed, weighted_runs
from check_sectors import nested, opposite
from check_turns import audit
from sparse import realize
from strip import score
from sublist import plan


def gain(a, b, c, d):
    u = "X" * a + "Y" * b
    v = "X" * c + "Y" * d
    total = 0
    for shift in range(1 - len(v), len(u)):
        p = u[max(0, shift) : min(len(u), shift + len(v))]
        q = v[max(0, -shift) : min(len(v), len(u) - shift)]
        assert len(p) == len(q)
        raw = sum(x != y for x, y in zip(p, q))
        extra = opposite(p, q[::-1]) - raw
        assert extra == min(sum(x == y == z for x, y in zip(p, q)) for z in "XY")
        total += extra
    assert total == min(a, d) * min(b, c)


def cyclic(w, stats):
    # Start at X after Y. Form both partitions in their actual forward order.
    k = next(j for j, c in enumerate(w) if c == "X" and w[j - 1] == "Y")
    w = w[k:] + w[:k]
    n = len(w)
    sizes = [len(list(g)) for _, g in groupby(w)]
    pairs = list(zip(sizes[::2], sizes[1::2]))
    cut1, cut2 = set(), set()
    for i in range(n):
        if w[i] != w[i - 1]:
            (cut1 if w[i] == "X" else cut2).add(i)
    optimum = max(nested(w[i:] + w[:i]) for i in range(n))
    total = 0
    for shift in range(n):
        q = "".join(w[(shift - i) % n] for i in range(n))
        # A backward tile starts at the last X of a forward X run.
        cuts = sorted(cut1 | {(shift - i + 1) % n for i in cut2}) + [n]
        v = sum(opposite(w[i:j], q[i:j][::-1]) for i, j in zip(cuts, cuts[1:]))
        assert v <= 2 * optimum
        stats["offsets"] += 1
        total += v
    assert total == 2 * w.count("X") * w.count("Y") + bonus(pairs)
    assert bound(pairs) == (total + 2 * n - 1) // (2 * n) <= optimum
    stats["circles"] += 1


def words(stats):
    rng = Random(3118)
    for _ in range(500):
        w = "".join(rng.choices("HP", k=rng.randrange(6, 66)))
        v, p, s = plan(w)
        if p:
            assert score(w, realize(len(w), p, s)) >= v
        assert v >= guaranteed(w)
        for trial in range(3):
            h = []
            for i, c in enumerate(w):
                if c == "H" and (not h or i - h[-1] > 1) and rng.randrange(5):
                    h.append(i)
            assert v >= guaranteed(w, h)
            stats["arbitrary"] += 1
    for _ in range(45):
        m = rng.randint(44, 91)
        q = rng.randint(1, m // 32)
        parts = []
        for p in range(2):
            values = [(7 * m + 15 * q - 1) // (15 * q)] * q
            for _ in range(m - sum(values)):
                values[rng.randrange(q)] += 1
            parts.append(values)
        w = ""
        for x, y in zip(*parts):
            for size in (x, y):
                if w:
                    w += "PP"
                w += "H" + "PPPH" * (size - 1)
        assert min(w[::2].count("H"), w[1::2].count("H")) == m
        pairs = weighted_runs(w)
        assert bonus(pairs) * 25 >= 49 * m * m
        v = guaranteed(w)
        assert 4 * v >= 3 * (m + 1)
        z, p, s = plan(w)
        assert score(w, realize(len(w), p, s)) >= z >= v
        stats["weighted"] += 1
    for q in (4, 5, 6):
        m = 32 * q
        lengths = [26, 38] * (q // 2) + [32] * (q % 2)
        blocks = lengths + lengths[::-1]
        w = "PP".join("H" + "PH" * 5 + "PPPH" * (l - 6) for l in blocks)
        h = [i for i, c in enumerate(w) if c == "H"]
        w = w[0] + "H" + w[2:]
        assert min(w[::2].count("H"), w[1::2].count("H")) == m
        pairs = weighted_runs(w, h)
        assert min(map(sum, zip(*pairs))) * 5 >= 14 * m
        assert 25 * bonus(pairs) >= 49 * m * m
        lower = guaranteed(w, h)
        v, p, s = plan(w)
        assert 4 * score(w, realize(len(w), p, s)) >= 4 * v >= 4 * lower >= 3 * (m + 1)
        stats["mixed"] += 1
    for _ in range(40):
        r = rng.choice([8, 12, 16])
        k = rng.randrange(5, 9)
        # Exactly 3/4 of the X runs are long enough on both sides.
        xs = [k] * (3 * r // 4) + [rng.randint(1, k - 1) for j in range(r // 4)]
        for j in range(2 * k * r - sum(xs)):
            xs[rng.randrange(3 * r // 4)] += 1
        rng.shuffle(xs)
        m = 2 * r * k
        pairs = [(2 * x, 2 * k) for x in xs]
        assert tuple(map(sum, zip(*pairs))) == (2 * m, m)
        assert 16 * bonus(pairs) >= 9 * m * m
        assert 4 * bound(pairs) >= 3 * (m + 1)
        w = "PP".join("H" + "PPPH" * (x - 1) + "PPH" + "PH" * (2 * k - 1) for x in xs)
        assert 2 * audit(w, 0, False, stats) >= bound(pairs)
        stats["capacity"] += 1


def check():
    stats = Counter()
    for params in product(range(1, 9), repeat=4):
        gain(*params)
        stats["tiles"] += 1
    for n in range(2, 13):
        for tail in product("XY", repeat=n - 2):
            cyclic("X" + "".join(tail) + "Y", stats)
    print(stats)
    words(stats)
    print(stats)


if __name__ == "__main__":
    check()
