"""Independent forward recurrence and audit of half-list drawings."""

from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random
from sparse import realize
from strip import score
from sync_arms import plan
from weighted import possibilities, optimize


@lru_cache(None)
def value(x, y, start, end):
    dp = {(0, 0, start): 0}
    for i, j, f in product(range(len(x)), range(len(y)), range(4)):
        if (i, j, f) not in dp:
            continue
        for a, b, g, pay, _ in possibilities(x, y, i, j, f):
            dp[a, b, g] = max(dp.get((a, b, g), -1), dp[i, j, f] + pay)
    return max(
        dp.get((len(x), len(y), g), -100) for g in range(4) if g & end == end
    )


def verify():
    patterns = [w for w in product((2, 4), repeat=5) if sum(w) <= 14]
    count = 0
    for x, y in product(patterns, repeat=2):
        for n in range(1, 6):
            # Only a single move or an empty prefix is needed.
            for i, s in [(0, 0), (1, 0), (1, 1), (1, 2)]:
                p = value(x[:i], y[:i], 0, s)
                repeat = value(x[i:] + x[:i], y[i:] + y[:i], s, s)
                q = value(x[i:n], y[i:n], s, 0)
                if repeat >= 8 and 5 * (p + q) + 7 >= 8 * n:
                    break
            else:
                raise AssertionError((x, y, n))
            count += 1
    print("independent checks", count)


def pieces(sites):
    gaps = [int(b - a > 2) for a, b in zip(sites, sites[1:])]
    ans = [0]
    for k in range(1, len(gaps) + 1):
        best = k
        for i in range(k - 1, -1, -1):
            w = gaps[i:k]
            if sum(w[:5]) > 2 or w[5:] != w[:-5]:
                break
            best = min(best, ans[i] + 1)
        ans.append(best)
    return ans[-1]


def check(word, stats, full):
    h = [i for i, ch in enumerate(word) if ch == "H"]
    arms = [[i for i in h if i % 2 == p] for p in range(2)]
    m = min(map(len, arms))
    b = sum(pieces(a[:m]) for a in arms)
    chosen = sorted(arms[0][:m] + arms[1][:m])
    cov = int(m > 0 and chosen[m] == chosen[m - 1] + 1)
    estimates = []
    for p in (0, 1):
        a = [i for i in chosen[:m] if i % 2 == p]
        y = [i for i in chosen[m:][::-1] if i % 2 != p]
        assert len(a) == len(y)
        if a and y[-1] == a[-1] + 1:
            a.pop()
            y.pop()
        if not a:
            estimates.append(0)
            continue
        v, steps = optimize(
            [j - i for i, j in zip(a, a[1:])],
            [i - j for i, j in zip(y, y[1:])],
        )
        pairs = [(a[0], y[0])] + [(a[i], y[j]) for i, j, _ in steps]
        draw = realize(len(word), pairs, [op for _, _, op in steps])
        assert score(word, draw) >= v + 1
        estimates.append(1 + v)
        stats["drawings"] += 1
    assert 5 * sum(estimates) >= 8 * (m - cov) - 6 - 7 * b
    if full:
        result, pairs, moves = plan(word)
        assert result >= max(estimates)
        if result:
            assert score(word, realize(len(word), pairs, moves)) >= result
        stats["interval"] += 1
    stats["words"] += 1
    stats["sufficient"] += int(m >= 14 * b + 27 + 16 * cov)


def examples():
    stats = Counter()
    for n in range(11):
        for w in product("HP", repeat=n):
            check("".join(w), stats, True)
    rng = Random(758)
    for k in range(400):
        check("".join(rng.choices("HP", k=rng.randrange(8, 80))), stats, k < 80)
    for k in range(24):
        word = "P" * rng.randrange(3) + "H"
        for j in range(2):
            if j:
                word += "P" * (2 * (k % 2)) + "H"
            pattern = rng.choice([x for x in product((0, 1), repeat=5) if sum(x) <= 2])
            for i in range(89 + rng.randrange(20)):
                d = rng.choice((4, 6, 8, 10)) if pattern[i % 5] else 2
                word += "P" * (d - 1) + "H"
        check(word + "P" * rng.randrange(3), stats, k < 3)
    # Each parity run has 60 sites, as in the limit construction.
    for sizes in ([1, 1] * 3, [1, 2, 2, 1, 1, 1], [1, 1] * 5):
        word = "PP".join(
            "H" + "".join(("PPP" if j % 5 in (1, 2) else "P") + "H"
                          for j in range(1, 60 * a)) for a in sizes
        )
        check(word, stats, False)
    print(stats)


if __name__ == "__main__":
    verify()
    examples()
