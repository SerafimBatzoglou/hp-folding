"""Check emitted paths by distances and recompute both FLEX.md bounds."""
from random import Random
from subprocess import run
from sys import argv
from checks import audit
from rows import ends
from frontier_check import cases
from strip_check import text


def extra():
    rng = Random(9182)
    for n in (12, 13, 14, 40, 70, 87, 88, 89, 90, 91, 128, 159):
        for pat in ("L", "0", "S", "0LLL", "LSSS", "000000000LLLL", "0000000000000000SLL"):
            for reps in range(3):
                g = [(0, 1, rng.choice((2, 3, 4, 5, 20, 91)))["0SL".index(pat[i % len(pat)])]
                     for i in range(n)]
                yield "P" * (reps * 7) + text(g) + "P" * ((2 - reps) * 13)
    for m in range(2, 26):
        for n in range(2, 10):
            yield "PPP" + text([0] * m + [n, n + 1, n + 5] + [0] * (m + 1)) + "PPPPPP"


def check(w, line):
    v, *a = map(int, line.split())
    assert len(a) == 2 * len(w)
    path = list(zip(a[::2], a[1::2]))
    assert audit(w, path) == v
    _, g, _ = ends(w)
    r = sum(x != 0 and y == 0 for x, y in zip([1] + g, g))
    b = 4 * len(g) - r - sum(x >= 2 for x in g)
    assert 18 * v >= 6 * b + len(g) - 53
    assert 20 * v >= 7 * b - 61
    if len(g) >= 90:
        assert 3 * v >= b + 7
    return any(y == 2 and w[i] == "H" for i, (_, y) in enumerate(path))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    words = list(cases()) + list(extra())
    p = run([argv[1], "--flex"], input="".join(w + "\n" for w in words),
            check=True, text=True, capture_output=True)
    lines = p.stdout.splitlines()
    assert len(words) == len(lines)
    blocks = sum(check(w, line) for w, line in zip(words, lines))
    assert blocks
    print(len(words), "walks checked,", blocks, "using a dense block")
