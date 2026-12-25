"""Finite certificate and physical regression checks for PROMOTE.md."""

from itertools import product
import promote
from checks import audit
from rows import score


def choices(a, b, kind):
    # Explicit formula, independent of the solver. (side,offset) indexes a tip.
    x, y = max(-1, a - 1), max(-1, b - 1)
    if kind == 0:
        if a <= 0:
            yield (0, y), 0, 0
        if b <= 0:
            yield (x, 0), 1, 0
    elif kind == 1:
        if a == -1:
            yield (0, y), 0, -1
        if a <= 0:
            yield (1, y), 0, 0
        if b == -1:
            yield (x, 0), 1, -1
        if b <= 0:
            yield (x, 1), 1, 0
    else:
        if a == -1:
            yield (1, y), 0, -1
        if b == -1:
            yield (x, 1), 1, -1


def local():
    for a, b, k in product(range(-1, 2), range(-1, 2), range(3)):
        assert set(choices(a, b, k)) == set(promote.moves((a, b), k))
    blocks = {
        "L": "B",
        "SLL": "BAB",
        "SSSS": "BA*",
        "SSSL": "BA*",
        "SSLS": "BA*",
        "SLSS": "BA*",
        "SLSL": "BA*",
        "SSLLS": "BAA*",
        "SSLLLS": "BAba*",
        "SSLLLL": "BABABA",
    }
    for w, ops in blocks.items():
        state = (1, 0)
        i = 0
        for op in ops:
            if op == "*":
                assert "S" in w[i : i + 2]
                kind, side, left = 2, 1, -1
                i += 2
            else:
                kind, side, left = (
                    int(w[i] == "L"),
                    int(op.upper() == "B"),
                    -int(op.islower()),
                )
                i += 1
            (state,) = [
                s for s, p, q in choices(*state, kind) if p == side and q == left
            ]
        assert i == len(w) and min(state) <= 0
        assert 2 * len(w) - 3 * w.count("L") <= 10 * ops.count("*")
    for letters in product("SL", repeat=6):
        assert sum("".join(letters).startswith(w) for w in blocks) == 1
    assert (
        max(
            2 * i - 3 * letters.count("L")
            for i in range(6)
            for letters in product("SL", repeat=i)
            if not any("".join(letters).startswith(w) for w in blocks)
        )
        == 6
    )
    print("10 blocks cover all signatures; maximum terminal debt 6")


def small():
    tested = 0
    for n in range(3, 13):
        for w in product(range(1, 3), repeat=n):
            upper = (4 * (n + 1) + 1 - w.count(2)) // 2
            word = "H" + "".join("P" * i + "H" for i in w)
            x = audit(word, promote.promoted(word))
            assert 5 * x >= 3 * upper, (w, x, upper)
            tested += 1
    print(tested, "short signatures passed")


def lanes():
    for side in range(2):
        for a in list(range(1, 100)) + [1000, 1001]:
            for p, q in [(a, 1), (1, a)]:
                w = "H" + "P" * p + "H" + "P" * q + "H"
                room = promote.interior((p, q), side, -1)
                assert audit(w, [(0, 0)] + room + [(1, 0)]) == 3
                assert all(
                    -1 <= x - side <= 1 and (y > 0 if side else y < 0) for x, y in room
                )
    tests = 0
    for n in range(1, 8):
        for g in product((1, 2, 3, 6), repeat=n):
            w = "PPH" + "".join("P" * k + "H" for k in g) + "PPP"
            path = promote.promoted(w)
            v = audit(w, path)
            assert score(w, path) == v
            assert v >= n + min(3, n - 1) + promote.plan(g[3:])[0]
            tests += 1
    print(tests, "positive gap lists passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    local()
    small()
    lanes()
