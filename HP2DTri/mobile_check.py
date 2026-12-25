"""Geometric replay and adverse tests for the two-thirds algorithm."""
from itertools import product
from random import Random
from sys import argv
from checks import audit
from layouts import library, render
from mobile import DEFAULT, plans
from ports import upper
from rows import ends
from strip_check import text


def check_records():
    rng = Random(10341)
    count = 0
    for w, (record, rev) in library().items():
        for n in (2, 3, 4, 5, 12, 13, None):
            g = [(0, 1, n or rng.randrange(2, 200))["0SL".index(c)] for c in w]
            left, right = rng.randrange(21), rng.randrange(21)
            word = "P" * left + text(g) + "P" * right
            if rev:
                path = render(right, g[::-1], left, record[:4])[::-1]
            else:
                path = render(left, g, right, record[:4])
            assert audit(word, path) == record[-1]
            assert 3 * record[-1] >= 2 * upper(g)
            count += 1
    print(count, "layout expansions verified", flush=True)


def cases():
    yield ""
    yield "PPP"
    yield "PPPHPP"
    for n in range(9):
        for flags in product((0, 1, 2), repeat=n):
            yield "PPP" + text(flags) + "PP"
    rng = Random(56191)
    for w in library():
        g = [(0, 1, rng.randint(2, 69))["0SL".index(c)] for c in w]
        yield "P" * rng.randint(0, 12) + text(g) + "P" * rng.randint(0, 12)
    for n in (9, 18, 19, 23, 24, 25, 26, 31, 32, 33, 34, 35, 70, 71, 72, 73,
              81, 82, 89, 90, 255, 256, 257, 512, 513):
        for pattern in ("0", "L", "S", "0000000000000LLLS", "LLLLLLLS", "0SL0LL"):
            seq = (pattern * n)[:n]
            g = [(0, 1, rng.randint(2, 13))["0SL".index(c)] for c in seq]
            yield "PPPPP" + text(g) + "PPPPPP"
        for _ in range(2):
            yield text(rng.choices([0, 0, 1, 2, 3, 4, 17], k=n))
    for p in (2, 3, 1000, 1001):
        yield "P" * p + text([0, p, p + 1, 0, 1, p] * 5) + "P" * (p + 1)


def replay(executable):
    words = list(cases())
    paths = n = improved = 0
    for word, candidates in zip(words, plans(words, executable), strict=True):
        n += 1
        for s, path in candidates:
            assert audit(word, path) == s
            paths += 1
        _, g, _ = ends(word)
        r = sum(x != 0 and y == 0 for x, y in zip([1] + g, g))
        b = 4 * len(g) - r - sum(x >= 2 for x in g)
        for s, _ in candidates[:2]:
            assert 14 * s >= 5 * b - 43
        u = upper(g) if len(g) < 35 else (b + 7) // 2
        best = max(s for s, _ in candidates)
        assert 3 * best >= 2 * u and 7 * best >= 5 * u - 39, word
        improved += 3 * max(s for s, _ in candidates[:2]) < 2 * u
    assert n == len(words) and improved > 0
    print(n, "inputs,", paths, "walks verified,", improved, "using the extra layouts")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check_records()
    replay(argv[1] if len(argv) == 2 else DEFAULT)
