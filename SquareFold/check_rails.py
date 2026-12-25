"""Direct physical checks and independent local saturation audit."""

from itertools import combinations, product
from random import Random
from rails import triple
from strip import score


def around(p):
    return {p + 1, p - 1, p + 1j, p - 1j}


def local():
    # X occupy even sites relative to a P between Y's.
    # Each specified H must have exactly two H neighbors. Every other
    # neighbor of it is a backbone P. An X-side pair cannot share one.
    def consistent(h, p):
        if h & p:
            return False
        # The forced H-P backbone edges cannot close a four-cycle.
        for i, j in combinations(p, 2):
            if len(around(i) & around(j) & h) > 1:
                return False
        for v in h:
            if len(around(v) & h) > 2 or len(around(v) & p) > 2:
                return False
        for v in p:
            if len(around(v) & h) > 1 + int((v.real + v.imag) % 2 == 0):
                return False
        return True

    count = 0
    for a, b in combinations(around(0), 2):
        for x, y in product(
            combinations(around(a) - {0}, 2), combinations(around(b) - {0}, 2)
        ):
            h = {a, b, *x, *y}
            p = (around(a) - set(x)) | (around(b) - set(y))

            def extend(h, p, sites):
                if not consistent(h, p):
                    return 0
                if not sites:
                    if a == -b:
                        assert sum(x) != 2 * a and sum(y) != 2 * b
                        assert 2 * a in h and 2 * b in h
                        for c, pair in ((a, x), (b, y)):
                            assert sum(pair) - c in h
                    else:
                        assert sum(x) == 2 * a and sum(y) == 2 * b and a + b in h
                    return 1
                c = sites[0]
                return sum(
                    extend(h | set(z), p | (around(c) - set(z)), sites[1:])
                    for z in combinations(around(c), 2)
                )

            count += extend(h, p, list(set(x) | set(y)))
    assert count > 0
    print(count, "consistent saturated pair neighborhoods")


def check(gaps, pre, post):
    w = "P" * pre + "H" + "".join("P" * (t - 1) + "H" for t in gaps) + "P" * post
    v = triple(w)
    assert score(w, v) == w.count("H") - 1
    hs = [z for i, (x, y) in enumerate(v) if w[i] == "H" for z in [x + 1j * y]]
    # Verify the contact path explicitly.
    k = len(hs) // 4
    if gaps[3 * k - 1] == 3:
        hs.reverse()
    left = hs[:k][::-1]
    middle = hs[k : 3 * k]
    right = hs[3 * k :][::-1]
    order = []
    for i in range(k):
        order.extend([right[i], middle[2 * i], left[i], middle[2 * i + 1]])
    assert all(abs(a - b) == 1 for a, b in zip(order, order[1:]))
    assert sorted(len(around(a) & set(hs)) for a in hs) == [1, 1] + [2] * (4 * k - 2)


def run():
    local()
    count = 0
    for k in (1, 2, 3):
        for a, b in product([3, 5, 7], repeat=2):
            if max(a, b) < 5:
                continue
            for v in product([4, 6, 8, 10], repeat=2 * k - 2):
                check(
                    list(v[: k - 1]) + [a] + [2] * (2 * k - 1) + [b] + list(v[k - 1 :]),
                    2,
                    2,
                )
                count += 1
    print(count, "short spacing patterns")
    rng = Random(291)
    for _ in range(500):
        k = rng.randint(1, 30)

        def arm():
            return [2 * rng.randint(2, 40) for _ in range(k - 1)]

        gaps = (
            arm()
            + [2 * rng.randint(1, 50) + 1]
            + [2] * (2 * k - 1)
            + [2 * rng.randint(2, 50) + 1]
            + arm()
        )
        check(gaps, rng.randrange(32), rng.randrange(32))
    print("500 variable-length tests")


if __name__ == "__main__":
    run()
