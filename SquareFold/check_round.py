"""Check the rounding arithmetic, coarse counts, and end-to-end folds."""

from math import comb, gcd
from fractions import Fraction
from random import Random
from capacity import costs, fold, match
from strip import score
from star import star


def counts(x, y):
    # Burnside for the X compositions, independently count max-first Y compositions.
    for r in range(1, 8):
        xclasses = (
            sum(
                comb(x * gcd(i, r) // r - 1, gcd(i, r) - 1)
                for i in range(r)
                if x * gcd(i, r) % r == 0
            )
            // r
        )

        def bounded(n, k, b):
            return sum(
                (-1) ** i * comb(k, i) * comb(n - 1 - b * i, k - 1)
                for i in range(k + 1)
                if n - b * i >= k
            )

        starts = 1 if r == 1 else sum(bounded(y - v, r - 1, v) for v in range(1, y))
        print(x, y, r, xclasses * comb(y - 1, r - 1), starts * comb(x - 1, r - 1))


def rounded(m):
    bound = (179 * m + 230) // 231
    if m <= 13:
        bound = max(bound, m - int(m >= 8))
    if 13 <= m <= 16:
        bound = max(bound, m - 2)
    if 14 <= m <= 19:
        bound = max(bound, m - 3)
    return bound


def run():
    counts(26, 16)
    counts(27, 19)
    assert max(Fraction(k * (9 - 2 * k), 14) for k in range(5)) == Fraction(5, 7)
    assert 1 - (3 + Fraction(5, 7)) / Fraction(33, 2) == Fraction(179, 231)
    assert Fraction(179, 231) * 31 > Fraction(3, 8) * (62 + 2)
    assert [m for m in range(3, 31) if (179 * m + 230) // 231 * 8 < 6 * m + 6] == [
        5,
        6,
        9,
        10,
        14,
        18,
    ]
    for m in range(3, 31):
        assert 8 * rounded(m) >= 6 * m + 6

    rng = Random(238)

    def split(n, r, lb):
        cuts = (
            [0]
            + sorted(rng.sample(range(1, n - r * (lb - 1)), r - 1))
            + [n - r * (lb - 1)]
        )
        return [b - a + lb - 1 for a, b in zip(cuts, cuts[1:])]

    for trial in range(1400):
        m = trial % 48 + 1
        x = y = m
        if trial % 5 < 2:
            x += rng.randrange(1, 10)
        elif trial % 5 < 4:
            y += rng.randrange(1, 10)
        lb = 2 if trial % 2 and y >= 2 else 1
        r = rng.randint(1, min(7, x, y // lb))
        seq = "".join(
            "X" * a + "Y" * b for a, b in zip(split(x, r, 1), split(y, r, lb))
        )
        k = rng.randrange(len(seq)) if lb == 1 else 0
        seq = seq[k:] + seq[:k]
        h = [rng.randrange(3)]
        for a, b in zip(seq, seq[1:]):
            d = 5 + 2 * rng.randrange(4)
            if a == b:
                d = (
                    2
                    if a == "Y" and lb == 2
                    else 2 * rng.randrange(1 if a == "Y" else 4 - lb, 8)
                )
            h.append(h[-1] + d)
        v = set(h)
        w = "".join("H" if i in v else "P" for i in range(h[-1] + 1 + rng.randrange(3)))
        p = (h[0] + int(seq[0] == "Y")) % 2
        assert costs(h, p) == 0
        f = len(match(h, p))
        assert f >= rounded(m)
        val = score(w, fold(w, h, p))
        assert val >= f
        if m <= 2:
            val = max(val, score(w, star(w)))
        ends = [i for i in (0, len(w) - 1) if w[i] == "H"]
        upper = min(
            x * y,
            2 * x + sum(i % 2 == p for i in ends),
            2 * y + sum(i % 2 != p for i in ends),
        )
        assert 8 * val >= 3 * upper, (x, y, w, val, upper)
    print("Passed 1400 walks and the endpoint arithmetic.")


if __name__ == "__main__":
    run()
