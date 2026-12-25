"""Check the circle lemma separately, then measure the actual physical walks."""

from itertools import combinations, product
from random import Random

from sparse import sparse, ceiling
from strip import score


def pivot_test(m):
    # Only test the hard case where every length-m block is as balanced as possible.
    k = m // 2
    tested = 0
    for extra in combinations(range(1, 2 * m), m - 1):
        w = [0] * (2 * m)
        w[0] = 1
        for i in extra:
            w[i] = 1
        w = w * 2
        if any(sum(w[i : i + m]) > k + 1 for i in range(2 * m)):
            continue
        for i in range(2 * m):
            a = w[i : i + m]
            x = int(sum(a) > k)
            left = [v == x for v in a]
            right = [v != x for v in reversed(w[i + m : i + 2 * m])]
            assert sum(left) == sum(right) == k + 1
            if not left[0] and not right[0]:
                break
            # Each side has a skipped symbol after exactly one wanted symbol.
            if all(not r[r.index(True) + 1] for r in [left, right]):
                break
        else:
            raise AssertionError(w)
        tested += 1
    return tested


def exercise(w):
    h = [w[p::2].count("H") for p in range(2)]
    u = min(ceiling(w), h[0] * h[1])
    s = score(w, sparse(w))
    assert 8 * s >= 3 * u, (w, h, u, s)


def run():
    for m in [3, 5, 7, 9, 11]:
        print("half length", m, "close cases", pivot_test(m), flush=True)
    cases = 0
    for k in range(1, 15):
        for pattern in product([2, 3], repeat=k - 1):
            w = "H" + "".join("P" * x + "H" for x in pattern)
            exercise(w)
            cases += 1
    print(cases, "gap parity patterns", flush=True)
    rng = Random(137)
    for _ in range(1200):
        k = rng.randrange(1, 60)
        gaps = [rng.randrange(2, 80) for _ in range(k - 1)]
        w = (
            "P" * rng.randrange(5)
            + "H"
            + "".join("P" * x + "H" for x in gaps)
            + "P" * rng.randrange(5)
        )
        exercise(w)
    exercise("")
    exercise("P" * 100)
    print("1200 random tests and 2 all-P tests", flush=True)


if __name__ == "__main__":
    run()
