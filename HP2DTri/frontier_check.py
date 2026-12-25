"""Check the C++ witness stream by pairwise lattice distances."""

from itertools import product
from random import Random
from subprocess import Popen, PIPE
from sys import argv
from checks import audit
from rows import ends, bounds
from strip_check import text


def cases():
    yield ""
    yield "PPPPP"
    yield "PPHPP"
    for k in range(9):
        for gap in product(range(3), repeat=k):
            yield "PPP" + text(gap) + "PPPP"
    for k in (2, 3, 4, 5, 50, 51, 1000, 1001):
        for pat in (
            "000LLL",
            "00000LLL",
            "000LLL0000000LSL",
            "LLSLLLL0LLL0",
            "SSSS",
            "LLLL",
        ):
            g = [(0, 1, k)["0SL".index(i)] for i in pat * 3]
            yield "P" + text(g) + "PPPP"
    rng = Random(64290)
    for n in (25, 55, 69, 70, 71, 72, 95, 120):
        for _ in range(25):
            yield "P" * rng.randrange(6) + text(
                rng.choices([0, 0, 1, 2, 3, 4, 9], k=n)
            ) + "P" * rng.randrange(6)
    for pat in ("000LLL0000000LSL", "0", "S", "L", "LLSLLLL0LLL0"):
        yield text(["0SL".index(i) for i in pat * 50])


def check(w, line):
    score, *a = map(int, line.split())
    assert len(a) == 2 * len(w)
    path = list(zip(a[::2], a[1::2]))
    assert audit(w, path) == score
    _, g, _ = ends(w)
    r = sum(y == 0 and x > 0 for x, y in zip([1] + g, g))
    l = sum(x >= 2 for x in g)
    assert 3 * score >= 4 * len(g) - r - l - 7
    if len(g) >= 71:
        assert 8 * score >= 5 * bounds(w)[2]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    words = list(cases())
    with Popen([argv[1]], stdin=PIPE, stdout=PIPE, text=True) as p:
        lines = p.communicate("".join(w + "\n" for w in words))[0].splitlines()
        assert p.returncode == 0 and len(lines) == len(words)
    for w, line in zip(words, lines):
        check(w, line)
    print(len(words), "physical walks verified")
