"""Cross-check the packed arithmetic against lists of independent integers.
This also tests cases that deliberately violate the width hypotheses.
"""

from itertools import product
from random import Random

B = 2**128
T = 2**120


def pack(xs):
    return int.from_bytes(b"".join(v.to_bytes(16, "little") for v in xs), "little")


def test(xs, ys, d):
    n = len(xs)
    m = ((1 << (128 * n)) - 1) // (B - 1)
    x, y = pack(xs), pack(ys)
    assert m == pack([1] * n)
    assert x + y == pack([a + b for a, b in zip(xs, ys)])
    assert T * m - x == pack([T - a for a in xs])
    assert x * 127 == pack([127 * a for a in xs])
    assert ((x >> d) & m) == pack([int(a % (2 ** (d + 1)) >= 2**d) for a in xs])
    assert (((x + (T - 1) * m) >> 120) & m) == pack([int(a != 0) for a in xs])
    assert (((x + T * m - y) >> 120) & m) == pack([int(a >= b) for a, b in zip(xs, ys)])
    assert (((x + T * m - y - m) >> 120) & m) == pack(
        [int(a > b) for a, b in zip(xs, ys)]
    )
    # Enumerate each set position without using the low-bit trick.
    places = [[j for j, s in enumerate(bin(a)[:1:-1]) if s == "1"] for a in xs]
    for k in range(max(map(len, places), default=0)):
        h = x & (T * m - x)
        assert h == pack([2 ** p[k] if k < len(p) else 0 for p in places])
        x -= h
    assert x == 0


def run():
    assert __debug__
    # A missing local bound really can corrupt the next block.
    assert pack([B - 1, 0]) + 1 == pack([0, 1])
    assert pack([0, 1]) - 1 == pack([B - 1, 0])
    edge = (0, 1, 2, 3, 2**56 - 1, 2**56, 2**112 - 1, 2**119, T - 2, T - 1)
    count = 0
    for a, b, c in product(edge, repeat=3):
        test([a, b, c], [c, a, b], count % 128)
        count += 3
    r = Random(13579)
    for n in (0, 1, 2, 3, 7, 31, 128, 511, 2048):
        for d in (0, 1, 55, 56, 112, 119, 120, 127):
            test(
                [r.randrange(T) for _ in range(n)],
                [r.randrange(T) for _ in range(n)],
                d,
            )
            count += n
    print(count, "fields, two deliberately invalid arithmetic examples")


if __name__ == "__main__":
    run()
