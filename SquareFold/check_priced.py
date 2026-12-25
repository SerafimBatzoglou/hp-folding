"""Independent slot, nested-weight, schedule and geometric audits."""

from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random

from balance import mask, overlap, slots
from priced import blocks, both, bound, draw, maximum, optimize, units, fold


def pairs_value(w, pairs):
    return sum((3 if w[i] == "L" or w[j] == "L" else 4) for i, j in pairs)


def circle(w, c):
    a, b, l = w.count("X"), len(w) - w.count("X"), w.count("L")
    binary = w.replace("L", "Y").replace("S", "Y")
    val, pairs = maximum(w)
    seq = [i for i, j in pairs] + [j for i, j in pairs[::-1]]
    assert len(seq) == len(set(seq))
    assert sum(i > j for i, j in zip(seq, seq[1:] + seq[:1])) <= 1
    assert all(binary[i] != binary[j] for i, j in pairs)
    assert val == pairs_value(w, pairs)

    @lru_cache(None)
    def linear(s):
        if len(s) < 2:
            return 0
        if (s[0] == "X") == (s[-1] == "X"):
            return max(linear(s[1:]), linear(s[:-1]))
        return max(linear(s[1:]), linear(s[:-1]),
                   linear(s[1:-1]) + (3 if "L" in s[0] + s[-1] else 4))

    assert val == max(linear(w[i:] + w[:i]) for i in range(len(w)))
    c["circles"] += 1
    if a < b or not b:
        return
    f, g = slots(binary), slots(binary, True)
    r = 1
    for row in (f, g):
        z = mask(binary, row)
        r *= sum(u and not z[i-1] for i, u in enumerate(z))
    paid = 0
    for k in range(a):
        t = g[k:] + g[:k]
        full = overlap(binary, f, t)
        assert len(set(i for i, j in full)) == len(set(j for i, j in full)) == len(full)
        loss = 0
        extra = 0
        for i in range(a):
            u, v = w[f[i][-1]], w[t[i][-1]]
            if "X" not in (u, v):
                loss += 3 if u == v == "L" else 4
                nxt = (i + 1) % a
                extra += int(w[f[nxt][-1]] == w[t[nxt][-1]] == "X")
        q = pairs_value(w, full)
        assert 2 * val >= q >= 2 * (4 * b - l) - loss + 3 * extra
        paid += q
        c["shifts"] += 1
    assert 2 * a * val >= paid >= 2 * a * (4 * b - l) - 4 * b * b + l * l + 3 * r
    if a == 2 * b - l:
        assert 2 * val >= 3 * a + int(l < b)
        c["balanced"] += 1


def test(w, plan, c):
    n = len(w) + 4 + len(w) % 2
    low, odds, cuts = bound(plan, n)
    total = sum(2 * len(xs) + len(ys) for s, xs, ys in plan)
    assert total == 2 * low + odds + 2 * cuts
    value, moves = optimize(plan, n)
    assert value >= low
    v, claims = draw(w, moves)
    assert len(set(v)) == len(w) == len(v)
    def near(i, j):
        return abs(v[i][0] - v[j][0]) + abs(v[i][1] - v[j][1]) == 1
    assert all(near(i, i+1) for i in range(len(w)-1))
    assert len({tuple(sorted(z)) for z in claims}) == value == len(claims)
    assert all(w[i] == w[j] == "H" and abs(i-j) > 1 and near(i, j) for i, j in claims)
    c["walks"] += 1
    c["claims"] += value
    c["cuts"] += cuts
    c["squares"] += sum(m[-2] == "square" for m in moves)
    c["odd blocks"] += odds
    c["below floor"] += value < total // 2
    if len(plan) == 1:
        assert value >= total // 2
        c["one block"] += 1
    return value, total, odds, cuts


def fixed(pattern, rng=None):
    # Capital means no orientation change. Lowercase starts a new block.
    # The two arms are assembled independently before choosing actual indices.
    pos, sign = [0, 0], 1
    batches = []
    for k, letter in enumerate(pattern):
        sw = letter.islower()
        if sw:
            sign *= -1
        if k:
            for i in (0, 1):
                gap = 3 if sw else 4
                if not sw and i == (sign == 1) and letter == "S" and rng and rng.randrange(2):
                    gap = 2
                pos[i] += gap + (2 * rng.choice([0, 0, 0, 3, 11]) if rng else 0)
        if not k or sw:
            batches.append((sign, [], []))
        _, xs, ys = batches[-1]
        xs.append(pos[sign == -1])
        ys.append(pos[sign == 1])
        if letter.upper() == "S":
            pos[sign == 1] += 2
            ys.append(pos[sign == 1])
    n = sum(pos) + 4
    plan, h = [], set()
    for s, xs, ys in batches:
        if s == 1:
            ys = [n - 1 - i for i in ys]
        else:
            xs = [n - 1 - i for i in xs]
        h.update(xs)
        h.update(ys)
        plan.append((s, xs, ys))
    w = "".join("H" if i in h else "P" for i in range(n))
    return w, plan


def main():
    c = Counter()
    for k in range(1, 10):
        for v in product("XSL", repeat=k):
            circle("".join(v), c)
    print(c, flush=True)
    first = True
    for k in range(1, 8):
        for u in product("SL", repeat=1):
            for v in product("SLsl", repeat=k - 1):
                pat = "".join(u + v)
                value, total, odds, cuts = test(*fixed(pat), c)
                if first and value < total // 2:
                    print("First fixed shortfall", pat, value, total, odds, cuts)
                    first = False
    print(c, flush=True)
    rng = Random(392617)
    for k in range(1200):
        alphabet = "SL" if k % 3 == 0 else "SLsl"
        pat = "S" + "".join(rng.choices(alphabet, k=rng.randint(7, 39)))
        test(*fixed(pat, rng), c)
    for k in range(1000):
        h = [rng.randint(0, 4)]
        p = k % 2
        for _ in range(rng.randint(8, 65)):
            i = h[-1]
            h.append(i + rng.choice([3, 3, 4, 4, 6, 7, 12] +
                                      ([2] * 7 if i % 2 != p else [])))
        hs = set(h)
        w = "".join("H" if i in hs else "P" for i in range(h[-1] + 1 + rng.randrange(4)))
        u = units(h, p)
        val, pairs = maximum("".join(a for a, _ in u))
        _, total, _, _ = test(w, blocks(u, pairs), c)
        assert total == val
    # The forward table alone misses one, even on an optimal nested matching.
    h = [0, 4, 7, 9, 13, 15, 19, 23, 25, 29, 31, 34, 38, 41, 45,
         48, 52, 56, 60, 64, 69, 71, 73]
    w = "".join("H" if i in h else "P" for i in range(74))
    u = units(h, 0)
    val, pairs = maximum("".join(a for a, _ in u))
    assert val == 32
    results = [test(w, g, c)[0] for g in both(blocks(u, pairs))]
    assert results == [15, 16] and c["below floor"] == 1
    v = fold(w, h, 0)
    assert sum(abs(v[i][0] - v[j][0]) + abs(v[i][1] - v[j][1]) == 1
               for i in h for j in h if i < j) >= 16
    print(c)


if __name__ == "__main__":
    main()
