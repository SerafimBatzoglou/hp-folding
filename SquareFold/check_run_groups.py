"""Geometric checks of the seven block estimates and the product theorem."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random
from sparse import realize, ceiling
from run_groups import block, fold, estimate, payment, selection, profile
from strip import score

RATES = [(17, 750), (16, 765), (15, 780), (14, 800), (12, 840)]


def bound(x, a, y, b):
    half = Fraction(1, 2)
    least = min(x, y)
    options = [
        min(x + half * a, y + half * b),
        Fraction(2, 3) * (x + y - abs(x + a - y - b)),
        2 * least - a - b,
    ]
    for n, l, r, k in [(x, a, y, b), (y, b, x, a)]:
        options.append(least + min(least * half, r - k) - l)
        options.append(min(n + l, r - k))
    return max(options)


def arm_check(x, y, stats):
    h = [0]
    for t in x + (3,) + y[::-1]:
        h.append(h[-1] + t)
    letters = ["P"] * (h[-1] + 1)
    for i in h:
        letters[i] = "H"
    w = "".join(letters)
    a, b = h[:len(x)+1], h[len(x)+1:][::-1]
    z, pairs, moves = block(len(w) + 2 + len(w) % 2, a, b)
    data = len(x), sum(d > 2 for d in x), len(y), sum(d > 2 for d in y)
    assert z - 1 >= bound(*data) == Fraction(payment(*data), 6)
    walk = realize(len(w), pairs, moves)
    assert score(w, walk) >= z
    assert sum(abs(walk[i][0] - walk[j][0]) + abs(walk[i][1] - walk[j][1]) == 1
               for i in a for j in b) >= z
    stats["arms"] += 1


def example(w, stats, check_all=True):
    parts = selection(w)
    if not parts:
        return
    r = len(parts) // 2
    N = len(w) + 2 + len(w) % 2
    data = [profile(N, a, 1) for a in parts]
    x, y = data[::2], data[1::2]
    vals = [sum(payment(*a, *y[(t-i) % r]) for i, a in enumerate(x)) for t in range(r)]
    direct = sum(payment(*a, *b) for a in x for b in y)
    assert sum(vals) == direct
    if min(v[0] for v in data) > 0:
        for ratio, rate in RATES:
            if 4 * max(v[0] for v in data) <= ratio * min(v[0] for v in data):
                m = min(sum(i for i, j in sites) for sites in (x,y))
                assert 1000 * direct >= 6 * rate * r * m
                stats["product"] += 1
    z, s = estimate(N, parts)
    assert z == 6 * r + max(vals)
    for t in range(r) if check_all else [s]:
        walk = fold(w, parts, t)
        v = score(w, walk)
        assert 6 * v >= 6 * r + vals[(t-1) % r]
        if t == s:
            assert 6 * v >= z
        stats["walks"] += 1
    stats["words"] += 1
    return z


def clipping():
    tested = 0
    for d, high in [(1, 4), (2, 6), (4, 5), (4, 10)]:
        runs = [(x, a) for x in range(14) for a in range(x + 1)]
        for (x, a), (y, b) in product(runs, repeat=2):
            u = max(d, min(high, x))
            v = max(d, min(high, y))
            clipped = payment(u, min(u, a), v, min(v, b))
            loss = 12 * (max(0, d-x) + max(0, d-y))
            assert payment(x, a, y, b) + loss >= clipped
            tested += 1
    print("clipping comparisons", tested)


def check():
    clipping()
    stats = Counter()
    options = [w for n in range(7) for w in product((2, 4), repeat=n)]
    for x, y in product(options, repeat=2):
        arm_check(x, y, stats)
    rng = Random(4238)
    for _ in range(250):
        a, b = [tuple(rng.choices((2,2,2,4,8,16), k=rng.randrange(4,29))) for _ in (1,2)]
        arm_check(a, b, stats)
    print(stats)
    for n in range(11):
        for w in product("HP", repeat=n):
            example("".join(w), stats)
    for _ in range(200):
        example("".join(rng.choices("PH", k=rng.randrange(12,70))), stats)
    for k in range(100):
        r = rng.randrange(4,15)
        w = []
        for i in range(2*r):
            if i:
                w.append("P" * (2 * rng.randrange(1,4)))
            w.append("H")
            gaps = rng.choice([4,17,rng.randrange(4,18)])
            for _ in range(gaps):
                w.append("P" * rng.choice([1,1,1,3,7]) + "H")
        w = "".join(w)
        assert 8 * example(w, stats, False) >= 18 * ceiling(w)
    for lower in [10,16,25,48]:
        for _ in range(2):
            parts = []
            for i in range(8):
                size = rng.choice([lower, lower + 3, 2 * lower])
                parts.append("H" + "".join("P" * rng.choice([1,1,3,5]) + "H"
                                          for j in range(size - 1)))
            w = "".join(parts)
            assert 8 * example(w, stats, False) >= 18 * ceiling(w)
    print(stats)


if __name__ == "__main__":
    check()
