"""Independent slow rung search and literal contact checks."""

from functools import lru_cache
from itertools import product
from math import comb, gcd
from random import Random
from collections import Counter
from chain import plan
from strip import score
from sparse import realize


def direct(w, *, extended=False):
    n = len(w) + 2 + len(w) % 2
    sites = {i for i, c in enumerate(w) if c == "H"}

    @lru_cache(None)
    def rec(i, j, clear):
        length = (j - i) % n
        best = 1
        for a in sites:
            d = (a - i) % n
            if not 0 < d < length:
                continue
            for b in sites:
                e = (j - b) % n
                if not e or d + e + 3 > length or (a - b) % 2 == 0:
                    continue
                blocked = 1 + rec(a, b, False)
                fresh = 1 + rec(a, b, True)
                left = [k for k in range(1, d) if (i + k) % n in sites]
                right = [k for k in range(1, e) if (j - k) % n in sites]
                if d % 2:
                    if (d == 1 and e == 1) or min(d, e) >= 3:
                        best = max(best, fresh)
                    if clear:
                        best = max(best, blocked + (d >= 3) + (e >= 3))
                    if min(d, e) >= 3 and (
                        (d >= 5 and any(k >= 3 and k % 2 for k in right))
                        or (e >= 5 and any(k >= 3 and k % 2 for k in left))
                    ):
                        best = max(best, blocked + 1)
                else:
                    best = max(best, blocked)
                    if clear:
                        best = max(best, blocked + 1, fresh)
                    if extended and d == e == 2:
                        best = max(best, fresh)
                    if min(d, e) >= 4:
                        best = max(best, fresh)
                        if clear or extended:
                            x = any(3 <= k <= d - 3 and k % 2 for k in left)
                            y = any(3 <= k <= e - 3 and k % 2 for k in right)
                            base = fresh if clear else blocked
                            best = max(best, base + x + y + x * y)
                        if any(
                            k % 2 == 0 and (k == 2 or clear or d >= 6) for k in right
                        ) or any(
                            k % 2 == 0 and (k == 2 or clear or e >= 6) for k in left
                        ):
                            best = max(best, blocked + 1)
        return best

    return max(
        (
            rec(i, j, True)
            for i in sites
            for j in sites
            if (i - j) % 2 and abs(i - j) >= 3
        ),
        default=0,
    )


def audited(w, slow, stats):
    v, p, steps = plan(w)
    if slow:
        assert v == direct(w), (w, v, direct(w))
    if not p:
        assert v == 0
        return
    vertices = realize(len(w), p, steps)
    stats.update(op.kind for op in steps)
    assert score(w, vertices) >= v
    assert len(set(vertices)) == len(w)
    contacts = set()
    for i, u in enumerate(vertices):
        if w[i] != "H":
            continue
        for j in range(i + 2, len(w)):
            x, y = vertices[j]
            if w[j] == "H" and abs(u[0] - x) + abs(u[1] - y) == 1:
                contacts.add((i, j))
    assert v <= len(contacts)
    assert all(tuple(sorted(pair)) in contacts for pair in p)
    if "HH" not in w:
        m = min(w[::2].count("H"), w[1::2].count("H"))
        if 3 <= m <= 18:
            assert 8 * v >= 6 * m + 6


def counts():
    total = 0
    for m in range(1, 19):
        s = 0
        for r in range(1, m + 1):
            v = sum(
                comb(m * gcd(k, r) // r - 1, gcd(k, r) - 1)
                for k in range(r)
                if m * gcd(k, r) % r == 0
            )
            s += (v // r) * comb(m - 1, r - 1)
        total += s
        print(m, s)
    print("total", total)


def run():
    counts()
    stats = Counter()
    for n in range(12):
        for t in product("HP", repeat=n):
            audited("".join(t), True, stats)
    for gaps in product([1, 2, 3, 4, 5, 6], repeat=5):
        audited("H" + "".join("P" * (d - 1) + "H" for d in gaps), True, stats)
    rng = Random(421)
    for i in range(600):
        n = rng.randint(5, 33)
        audited("".join(rng.choices("HP", k=n)), True, stats)
    for i in range(500):
        n = rng.randint(5, 43)
        w = (
            "P" * rng.randrange(5)
            + "H"
            + "".join("P" * rng.randrange(1, 22) + "H" for j in range(n))
            + "P" * rng.randrange(5)
        )
        audited(w, False, stats)
    print(stats)


if __name__ == "__main__":
    run()
