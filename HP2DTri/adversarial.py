"""Audit geometry and contact counts independently of the finite coverage code."""

from itertools import product
from math import isqrt
from random import Random
from algorithm import fold, plan, join
from caps import read, validate, interior, library
from strip_check import text
from checks import adjacent, audit, maps
from rows import bounds
from deep import moves, interior as route


def upper(w):
    h = w.count("H")
    if h <= 1:
        return 0
    b = 1 + isqrt(12 * h - 4)
    z = sum(a == c == "H" for a, c in zip(w, w[1:]))
    return min(bounds(w)[2], 3 * h - b - z)


def exact(n):
    possibilities = set(maps(n))
    for w in map("".join, product("HP", repeat=n)):
        ask = sum(
            1 << (i * n + j)
            for i in range(n)
            for j in range(i - 1)
            if w[i] == w[j] == "H"
        )
        opt = max((ask & m).bit_count() for m in possibilities)
        v = audit(w, fold(w))
        assert v <= opt <= upper(w) and 5 * v >= 3 * opt, (w, v, opt)
    return len(possibilities)


def test_caps():
    examples = {}
    checks = 0
    for cap in read():
        h, roads, _ = cap
        state, v = validate(cap)
        g = tuple(0 if not r else 1 if len(r) == 1 else 135 for r in roads)
        path = interior(cap, g, 83)
        w = "P" * 83 + text(g)
        audit(w, path)
        sites = {p for p, c in zip(path, w) if c == "H"}
        assert sites == set(h)
        # The extrapolated station and all off-axis points are counted physically.
        assert audit(w + "H", path + [(1, 0)]) == v + sum(x > 0 for x in g)
        for s, (x, f) in enumerate(state):
            assert all(u - s < x for u, y in path if (y > 0 if s else y < 0))
            assert bool(f) == ((x + s - 1, 2 * s - 1) in sites)
            if x < 0:
                assert (-1, 0) in sites
        examples[state] = w, path, v, g
        checks += 1
    variants = 0
    for g, tab in library().items():
        if not g:
            continue
        for s, (v, c) in tab.items():
            path = interior(c, g, 1)
            assert audit("P" + text(g), path) == sum(x > 0 for x in g) + v - s.count(
                (1, 1)
            )
            variants += 1
    print(checks, "layouts,", variants, "shortened variants")
    return examples


def joins(examples):
    # Every interface type represented by an actual cap, separated by a
    # single strip group. The two tails enter from opposite directions.
    cases = 0
    for s, (w, p, v, g) in examples.items():
        for n in range(1, 5):
            for u in product(range(3), repeat=n):
                for t, r, side, l in moves(s, u):
                    center = route(u, side, l)
                    for q, (z, a, b, h) in examples.items():
                        c = join(t, q, len(h))
                        if c is None:
                            continue
                        word = w + text(u)[1:-1] + z[::-1]
                        path = p + center + [(1 - x, -y) for x, y in reversed(a)]
                        real = audit(word, path)
                        assert real >= v + r + b + c + sum(x > 0 for x in g + u + h), (
                            s,
                            u,
                            q,
                        )
                        cases += 1
    print(cases, "one-group joins with two caps")


def check(g, a, b):
    w = "P" * a + text(g) + "P" * b
    v = audit(w, fold(w))
    pay = sum(i > 0 for i in g) + plan(g)[0]
    assert v >= pay and 5 * pay >= 3 * upper(w), (g, a, b, v, pay)


def stress():
    count = 0
    for m in range(9):
        for g in product(range(3), repeat=m):
            check(g, m % 2, 4)
            count += 1
    rng = Random(901)
    for m in [5, 6, 8, 9, 10, 11, 12]:
        for n in range(6, 34):
            for a, b in [(0, 0), (3, 7)]:
                g = [0] * m + [rng.choice([2, 3, 20, 21]) for _ in range(n)] + [0] * m
                check(g, a, b)
                count += 1
    for n in [12, 13, 18, 19, 49, 50, 100, 101, 102, 103, 138]:
        for _ in range(45):
            g = rng.choices([0, 0, 0, 1, 2, 3, 13], k=n)
            check(g, rng.randrange(10), rng.randrange(10))
            count += 1
    for n in [13, 14, 15]:
        check([0] * 8 + [1000 + i % 2 for i in range(n)] + [0] * 8, 100, 101)
        count += 1
    print(count, "stress words")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    examples = test_caps()
    joins(examples)
    for n in range(11):
        print(n, exact(n), "contact maps")
    stress()
