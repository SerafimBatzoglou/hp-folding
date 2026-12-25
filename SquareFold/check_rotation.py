"""Two independent checks of the global sum and exact probability polynomial."""

from fractions import Fraction
from itertools import product
from math import comb
from random import Random

from check_ledger import options
from ledger import balanced, ledger
from rotation import reward, summary
from strip import score


def physical_pair(a, b, c, d):
    full = (True, True)
    return max(
        x + y
        for mid, x in options((a, c), full)
        for end, y in options((b, d), mid)
        if end == full
    )


def polynomial():
    coeff = [0] * 13
    # P(label)=p^i (1-p)^j, p the probability of H.
    exponents = [(0, 3), (1, 2), (1, 2), (2, 1), (1, 1), (2, 0)]
    for t in product(range(6), repeat=4):
        v = physical_pair(*t)
        assert v == reward(*t)
        i, j = map(sum, zip(*(exponents[k] for k in t)))
        for u in range(13 - i - j):
            coeff[i + u] += v * comb(12 - i - j, u)
    print("degree 12 coefficients", coeff)
    assert sum(coeff) == 8755
    for i, x in enumerate(coeff):
        assert Fraction(x, comb(12, i)) >= 1 + Fraction(i, 6) - Fraction(
            i * (i - 1), 132
        )
    print("fair coin limit", Fraction(1, 4) + Fraction(sum(coeff), 8 * 2**12))


def explicit(w, seq):
    # Enumerate all starts. Reconstruct each pair directly from the two half words.
    m = len(seq) // 2
    circle = w + "P" * (2 + len(w) % 2)
    n = len(circle)

    def classify(i, j, d):
        if d * (j - i) % n == 2:
            return 4 + (circle[(i + d) % n] == "H")
        return int(circle[(i + d) % n] == "H") + 2 * (circle[(j - d) % n] == "H")

    total = 0
    seen = set()
    for r in range(2 * m):
        h = seq[r:] + seq[:r]
        x = [i for i in h[:m] if not i % 2]
        y = [j for j in reversed(h[m:]) if j % 2]
        assert len(x) == len(y)
        for i, j in zip(x, y):
            assert (i, j) not in seen
            seen.add((i, j))
            if abs(i - j) != 1:
                total += 2
        t = [
            (classify(x[k], x[k + 1], 1), classify(y[k], y[k + 1], -1))
            for k in range(len(x) - 1)
        ]
        if t:
            total += max(v for f, v in options(t[0], (True, True)) if all(f))
            total += max(v for f, v in options(t[-1], (True, True)))
            for (a, c), (b, d) in zip(t, t[1:]):
                total += physical_pair(a, b, c, d)
    assert len(seen) == m * m
    return total


def check(w):
    seq = balanced(w)
    tab = summary(w, seq)
    assert tab.total == explicit(w, seq), (w, seq, tab)
    assert score(w, ledger(w)) >= tab.bound
    assert tab.omitted <= 24 * tab.m


def run():
    polynomial()
    for n in range(12):
        for t in product("HP", repeat=n):
            check("".join(t))
    rng = Random(521)
    for _ in range(500):
        check("".join(rng.choices("HP", k=rng.randint(12, 100))))
    print("4095 short words and 500 random words")


if __name__ == "__main__":
    run()
