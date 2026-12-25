"""Audit the shorter circle construction, the inequality and the physical folds."""

from collections import Counter
from itertools import product
from random import Random
from balance import slots, stats, witness, overlap, halve
from check_turns import audit
from strip import score
from capacity import fold


def optimal(w):
    # Nested interval recursion on each possible cut.
    n = len(w)
    short = [0] * n
    prev = short
    for k in range(2, n + 1):
        row = [
            max(prev[i], prev[i - 1], short[i - 1] + (w[i] != w[i - k + 1]))
            for i in range(n)
        ]
        short, prev = prev, row
    return max(prev, default=0)


def cyc(seq, sign=1):
    return (
        len(set(seq)) == len(seq)
        and sum(sign * (y - x) < 0 for x, y in zip(seq, seq[1:] + seq[:1])) <= 1
    )


def test(w, c, slow=True):
    a, b = w.count("X"), w.count("Y")
    opt = optimal(w)
    p = witness(w)
    assert stats(w) <= len(p) <= opt
    if a > b > 0:
        assert 2 * a * opt > 2 * a * b - b * b
    if not slow:
        c["long"] += 1
        return
    s, t = slots(w), slots(w, True)
    assert len(s) == len(t) == a
    product_runs = 1
    for direction, row in [(1, s), (-1, t)]:
        all_indices = [x for part in row for x in part]
        assert sorted(all_indices) == list(range(len(w))) and cyc(
            all_indices, direction
        )
        u = ["".join(w[x] for x in part) for part in row]
        assert all(z == "X" or (z[-1] == "Y" and "Y" not in z[:-1]) for z in u)
        product_runs *= sum(z == "X" and u[i - 1] != "X" for i, z in enumerate(u))
    total = 0
    for k in range(a):
        pairs = overlap(w, s, t[k:] + t[:k])
        assert cyc([i for i, j in pairs]) and cyc([j for i, j in pairs], -1)
        assert all(w[i] != w[j] for i, j in pairs)
        h = halve(w, pairs)
        assert len(pairs) <= 2 * len(h) <= 2 * opt
        assert cyc([i for i, j in h] + [j for i, j in reversed(h)])
        assert all(w[i] != w[j] for i, j in h)
        total += len(pairs)
        c["shifts"] += 1
    assert total == 2 * a * b - b * b + product_runs
    c["words"] += 1
    c["matches"] += total


def physical(rng, c):
    for i in range(450):
        m = rng.randint(3, 39)
        xm, ym = m, m
        if i % 3 == 0:
            xm += rng.randint(1, 9)
        if i % 3 == 1:
            ym += rng.randint(1, 9)
        paired = i % 2 == 0
        if paired and ym % 2:
            ym += 1
        kinds = ["X"] * xm + ["Y"] * (ym // (1 + paired))
        rng.shuffle(kinds)
        h = [rng.randint(0, 5)]
        for k, v in enumerate(kinds):
            if k:
                if v == kinds[k - 1]:
                    d = 2 if v == "Y" else 4 if paired else 6
                else:
                    d = 3 if paired else 5
                h.append(h[-1] + d + 2 * rng.choice([0, 0, 0, 2, 7]))
            if v == "Y" and paired:
                h.append(h[-1] + 2)
        p = h[0] % 2 ^ int(kinds[0] == "Y")
        w = "".join("H" if i in h else "P" for i in range(h[-1] + 1 + rng.randrange(4)))
        assert w[p::2].count("H") == xm and w[1 - p :: 2].count("H") == ym
        token = "".join("XX" if i % 2 == p else "Y" for i in h)
        lower = (
            stats(token)
            if 2 * xm >= ym
            else stats(token.translate(str.maketrans("XY", "YX")))
        )
        opt = optimal(token)
        assert lower <= opt
        m = min(xm, ym)
        assert 4 * opt > 3 * m
        if paired:
            v = 2 * audit(w, p, False, c)
        else:
            walk = fold(w, h, p)
            v = score(w, walk)
            assert v == sum(
                abs(walk[i][0] - walk[j][0]) + abs(walk[i][1] - walk[j][1]) == 1
                for i in h
                for j in h
                if j - i > 1
            )
        assert v >= opt
        c["physical"] += 1


def check():
    c = Counter()
    for n in range(1, 15):
        for v in product("XY", repeat=n):
            if v.count("X") >= v.count("Y"):
                test("".join(v), c)
    print(c, flush=True)
    rng = Random(340610)
    for _ in range(300):
        a = rng.randint(10, 110)
        b = rng.randint(1, a)
        w = list("X" * a + "Y" * b)
        rng.shuffle(w)
        test("".join(w), c, False)
    physical(rng, c)
    print(c)


if __name__ == "__main__":
    check()
