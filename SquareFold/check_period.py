"""Exact local certificate for a pair of periodic gap pieces."""

from collections import Counter
from functools import lru_cache
from itertools import product
from check_arm_weights import moves


@lru_cache(None)
def consume(x, y, start):
    # Best score by final ray mask, using both lists in full.
    if not x or not y:
        return tuple(0 if not x and not y and f == start else -100 for f in range(4))
    values = [-100] * 4
    for i, j, g, twice in moves(x, y, start):
        for f, v in enumerate(consume(x[i:], y[j:], g)):
            if v >= 0:
                values[f] = max(values[f], v + twice // 2)
    return tuple(values)


def witness(x, y, n):
    a, b = x * 2, y * 2

    def best(i, j, start, need):
        scores = consume(a[i:j], b[i:j], start)
        return max(v for f, v in enumerate(scores) if f & need == need)

    for i, s in product(range(n + 1), range(4)):
        p = best(0, i, 0, s)
        q = best(i, n, s, 0)
        if p < 0 or q < 0 or 5 * (p + q) < 8 * n - 7:
            continue
        if best(i, i + 5, s, s) >= 8:
            return i, s
    raise AssertionError((x, y, n))


def certify():
    words = [w for w in product((2, 3), repeat=5) if w.count(3) <= 2]
    cases = Counter()
    for x, y, n in product(words, words, range(1, 6)):
        i, s = witness(x, y, n)
        cases[i, s] += 1
    print("templates", len(words), "proofs", sum(cases.values()), cases)


if __name__ == "__main__":
    certify()
