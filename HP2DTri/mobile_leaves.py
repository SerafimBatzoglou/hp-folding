"""Independent replay of the 41,754 concrete comparison cases."""
from functools import cache
from math import isqrt
from pathlib import Path
from random import Random
from sys import argv

from checks import audit
from mobile import DEFAULT, plans


def partitions(n, limit):
    if n == 0:
        yield ()
    for t in range(1, min(n, limit) + 1):
        for p in partitions(n - t, t):
            yield p + (t,)


@cache
def costs(h):
    # Enumerate integer partitions directly, without the DP in component.hpp.
    out = set()
    for p in partitions(h, h):
        d = [isqrt(12 * t - 4) + 1 for t in p]
        out.add((sum(d), sum(min(3, 2 * t - v) for t, v in zip(p, d))))
    return out


def bound(w):
    # Independently count the H/P boundaries and the alternating centers.
    trimmed = "H" + "".join({"0": "H", "S": "PH", "L": "PPH"}[c] for c in w)
    h = trimmed.count("H")
    z = sum(x == y == "H" for x, y in zip(trimmed, trimmed[1:]))
    cross = sum(x != y for x, y in zip(trimmed, trimmed[1:]))
    alt = sum(x == z0 != y for x, y, z0 in zip(trimmed, trimmed[1:], trimmed[2:]))
    p = trimmed.count("P")
    boundary = min(max(d, p - j) for d, j in costs(h))
    return min((4 * h + 2 - cross + alt) // 2, 3 * h - z - boundary)


def verify(trace, executable):
    rng = Random(99371)
    inputs = {}
    for line in Path(trace).read_text().splitlines():
        flags, upper = line.split()
        assert flags not in inputs and 1 <= len(flags) <= 34
        u = bound(flags)
        assert u == int(upper)
        inputs[flags] = u
    assert len(inputs) == 41754
    print(len(inputs), "independent upper bounds verified", flush=True)
    words = []
    for w in inputs:
        gaps = [(0, 1, rng.choice((2, 3, 4, 5, 10, 19)))["0SL".index(x)] for x in w]
        core = "H" + "".join("P" * i + "H" for i in gaps)
        words.append("P" * rng.randrange(11) + core + "P" * rng.randrange(11))
    minimum = 10**6
    tight = 0
    for w, u, opts in zip(words, inputs.values(), plans(words, executable), strict=True):
        score, path = max(opts, key=lambda pair: pair[0])
        assert score == audit(w, path)
        margin = 3 * score - 2 * u
        assert margin >= 0
        minimum = min(minimum, margin)
        tight += margin == 0
    print(len(words), "physical winners verified, minimum margin", minimum, "tight", tight)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    verify(argv[1], argv[2] if len(argv) > 2 else DEFAULT)
