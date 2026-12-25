"""Slow matching and physical checks independent of the finite induction."""

from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random
from weighted import match, weighted, optimize
from strip import score


def slow(w):
    n = len(w) + 2 + len(w) % 2
    hs = [k for k, ch in enumerate(w) if ch == "H"]
    t = [i for i in hs for _ in range(3 - int(i - 2 in hs))]
    h = len(t)
    t += [i + n for i in t]

    @lru_cache(None)
    def inside(i, j, odd):
        value = 0
        for a in range(i + 1, j):
            for b in range(a + 1, j):
                d = t[b] - t[a]
                if d < 3 or d % 2 == 0:
                    continue
                same = (t[i] - t[a]) % 2 == 0
                if not same and min(t[a] - t[i], t[j] - t[b]) < 3:
                    continue
                bonus = int(odd and same)
                value = max(value, bonus + inside(a, b, not bonus))
        return value

    return max(
        (
            inside(i, j, True)
            for i in range(h)
            for j in range(i + 1, i + h)
            if 3 <= t[j] - t[i] <= n - 3 and (t[i] - t[j]) % 2
        ),
        default=0,
    )


def audit_word(w, exact, stats):
    bound, pairs = match(w)
    if exact:
        assert bound == slow(w)
        stats["direct"] += 1
    used = set(x for p in pairs for x in p)
    assert all(i + 1 not in used for i in used)
    walk = weighted(w)
    assert len(w) == len(walk) == len(set(walk))
    v = score(w, walk)
    assert v >= bound
    assert v == sum(
        w[i] == w[j] == "H" and abs(x - a) + abs(y - b) == 1
        for i, (x, y) in enumerate(walk)
        for j, (a, b) in enumerate(walk)
        if j > i + 1
    )
    stats["words"] += 1


def audit_arms(x, y, f, stats):
    # Literal geometry above an occupied base row.
    v, steps = optimize(x, y, f)
    need = min(sum(2 + (d > 2) for d in arr) for arr in (x, y))
    assert 2 * v >= need - int(f != 3)
    clock = [sum(1 + (d > 2) for d in gaps) for gaps in (x, y)]
    assert 3 * v >= 2 * (len(x) + len(y) - abs(clock[0] - clock[1]) - int(f != 3))
    seen = {(0, 0), (1, 0)}
    pairs = [[(0, 0)], [(1, 0)]]
    X, Y = 0, 0
    i = j = 0
    for a, b, op in steps:
        assert (op.left[-1][0] + 1, op.left[-1][1]) == op.right[-1]
        for side, arm, gaps in ((0, op.left, x[i:a]), (1, op.right, y[j:b])):
            assert len(arm) == sum(gaps)
            p, q = side, 0
            for u, z in arm:
                assert abs(u - p) + abs(z - q) == 1
                p, q = u, z
                key = (X + u, Y + z)
                assert key not in seen and z >= 0
                if not Y + z:
                    assert f & (1 if X + u < 0 else 2)
                seen.add(key)
            t = 0
            for d in gaps:
                t += d
                p, q = arm[t - 1]
                pairs[side].append((X + p, Y + q))
        X, Y = pairs[0][-1]
        i, j = a, b
    assert v + 1 <= sum(
        abs(p - u) + abs(q - z) == 1 for p, q in pairs[0] for u, z in pairs[1]
    )
    stats["arms"] += 1


def check():
    stats = Counter()
    for n in range(10):
        for letters in product("HP", repeat=n):
            audit_word("".join(letters), True, stats)
    rng = Random(479)
    for i in range(500):
        audit_word("".join(rng.choices("HP", k=rng.randint(4, 16 if i < 150 else 65))), i < 150, stats)
    print("words", stats)
    arms = [w for n in range(7) for w in product((2, 4), repeat=n)]
    for x, y, f in product(arms, arms, [0, 3]):
        audit_arms(x, y, f, stats)
    for _ in range(1000):
        x, y = [
            [rng.choice([2, 2, 2, 4, 6, 8, 12, 20]) for _ in range(rng.randrange(30))]
            for _ in range(2)
        ]
        audit_arms(x, y, rng.randrange(4), stats)
    print("all", stats)


if __name__ == "__main__":
    check()
