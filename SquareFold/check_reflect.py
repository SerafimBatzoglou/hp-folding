"""Audit all cut choices independently using actual index distances."""

from itertools import product
from random import Random
from reflect_runs import runs, plans, draw
from strip import score


def check(w):
    h = [i for i, c in enumerate(w) if c == "H"]
    blocks = runs(h)
    xs = [len(a) for a in blocks[::2]]
    ys = [len(a) for a in blocks[1::2]]
    r = len(xs)
    if not r:
        return 0
    m = min(sum(xs), sum(ys))
    total = 0
    best = 0
    for low, pairs in plans(blocks):
        v = draw(len(w), pairs)
        actual = score(w, v)
        # Recompute the promised individual edges in backbone order.
        k = [t for t, (a, b) in enumerate(pairs) if len(a) != len(b)]
        use = set(k[::2])
        if k and len(k) % 2 == 0:
            cut = k[-1]
        else:
            cut = len(pairs)
        want = set()

        def contact(i, j):
            assert abs(i - j) >= 3 and abs(i - j) % 2
            assert abs(v[i][0] - v[j][0]) + abs(v[i][1] - v[j][1]) == 1
            want.add(tuple(sorted((i, j))))

        for side, piece in enumerate([pairs[:cut], pairs[cut:][::-1]]):
            last = None
            for z, (a, b) in enumerate(piece):
                if side:
                    a, b = b[::-1], a[::-1]
                if (not side and z in use) or (side and z == len(piece) - 1):
                    if len(a) > len(b):
                        contact(a[0], b[0] if last is None else last[0])
                        a = a[1:]
                    else:
                        contact(b[0], a[0] if last is None else last[1])
                        b = b[1:]
                for i, j in zip(a, b):
                    contact(i, j)
                    last = i, j
        assert len(want) == low <= actual
        total += sum(2 * min(len(a), len(b)) + int(len(a) != len(b)) for a, b in pairs)
        best = max(best, low)
    assert total == sum(2 * min(a, b) + int(a != b) for a in xs for b in ys)
    if m >= 3 and total * 2 > 3 * m * r:
        assert 8 * best >= 6 * m + 6
    u = max(xs + ys)
    l = min(xs + ys)
    if 3 * u - 5 * l - 4 <= 0 or (3 * u - 5 * l - 4) ** 2 < 4 * l * u:
        assert total * 2 > 3 * m * r
    return r


def run():
    total = 0
    for n in range(2, 10):
        for gaps in product([2, 3, 4, 5], repeat=n - 1):
            total += check("H" + "".join("P" * (d - 1) + "H" for d in gaps))
    print("all short gap lists", total, flush=True)
    rng = Random(274)
    for t in range(850):
        L = rng.randrange(1, 8)
        U = (25 * L) // 9 + 1 if t % 2 else 7 * L
        a = "".join(
            str(i % 2) * rng.randint(L, U) for i in range(2 * rng.randrange(1, 11))
        )
        j = rng.randrange(len(a))
        a = a[j:] + a[:j]
        w = "P" * rng.randrange(4) + "H"
        for x, y in zip(a, a[1:]):
            d = 2 * rng.randint(1, 5) + int(x != y)
            w += "P" * (d - 1) + "H"
        total += check(w + "P" * rng.randrange(4))
    print("including longer lists", total)


if __name__ == "__main__":
    run()
