"""Stress the rerouting independently of the optimal nested matching rule."""

from collections import Counter
from itertools import product
from random import Random

from check_balance import optimal
from pivot import draw, match, repack, construct, cost


def audit(w, g, c, joined=False):
    n = len(w)
    v, claims, lost = draw(w, g, rewire=True, join_ends=joined)
    assert len(v) == len(set(v)) == n
    def near(i, j):
        return abs(v[i][0] - v[j][0]) + abs(v[i][1] - v[j][1]) == 1
    assert all(near(i, i + 1) for i in range(n - 1))
    assert not joined or near(0, n - 1)
    assert len(set(claims)) == len(claims)
    assert all(abs(i - j) > 1 and w[i] == w[j] == "H" and near(i, j)
               for i, j in claims)
    # Reconstruct disjoint squares from actual edges for consecutive groups.
    expected = set()
    squares = 0
    fourth = set()
    for s, _, a, b in lost:
        assert s == "V" and abs(a - b) == 4 and not {a, b} & fourth
        fourth.update([a, b])
    skipped = {j for s, j, _, _ in lost}
    assert len(skipped) == len(lost)
    i = 0
    while i < len(g):
        left, x, ys = g[i]
        if len(ys) == 2 and i + 1 < len(g) and (x, g[i + 1][2][0]) in claims:
            other, a, b = g[i + 1]
            assert other != left and len(b) == 1
            z = {(x, ys[0]), (a, ys[0]), (x, b[0]), (a, b[0])}
            assert z.issubset(claims)
            expected |= z
            squares += 1
            i += 2
        else:
            expected.update((x, y) for y in ys if y not in skipped)
            i += 1
    assert set(claims) == expected
    assert len(claims) == sum(len(z) for _, _, z in g) + squares - len(lost)
    c["squares"] += squares
    c["claims"] += len(claims)
    c["walks"] += 1
    c["four losses"] += len(lost)
    c["joined"] += int(joined)
    c["max squares"] = max(c["max squares"], squares)
    return len(claims)


def example(seq, flip):
    # The two arms are horizontal lists of indices before drawing.
    # Start the first group with a single and choose a three-step inner cap.
    a, b = [0], [0]
    g = [(True, 0, [0])]
    left = True
    for d, e, r in seq:
        left ^= bool(d % 2)
        x, y = (a, b) if left else (b, a)
        x.append(x[-1] + d)
        y.append(y[-1] + e)
        ys = [y[-1]]
        if r:
            y.append(y[-1] + r)
            ys.append(y[-1])
        g.append((left, x[-1], ys))
    n = a[-1] + b[-1] + 4
    h = set(a) | {n - 1 - j for j in b}
    plan = []
    for left, x, ys in g:
        if not left:
            x = n - 1 - x
        else:
            ys = [n - 1 - i for i in ys]
        if flip:
            x = n - 1 - x
            ys = [n - 1 - i for i in ys]
        plan.append((left != flip, x, ys))
    w = "".join("H" if i in h else "P" for i in range(n))
    return w[::-1] if flip else w, plan


def check():
    c = Counter()
    # The first move produces V. The middle double includes the short-rise
    # exception. The last two moves turn through a singleton and back.
    for d, e, r, u, v, flip in product([4, 6, 8, 20], [2, 4, 6, 18],
                                      [2, 4, 14], [3, 5, 11], [3, 7], [0, 1]):
        for prefix in [[], [(3, 5, 6)]]:
            for double in [(d, e, r), (d - 1, e + 1, r)]:
                g = prefix + [double, (u, v, 0), (3, 3, 6)]
                w, plan = example(g, flip)
                audit(w, plan, c)
    print(c, flush=True)
    rng = Random(380530)
    for k in range(1800):
        h = [2]
        p = k % 2
        for _ in range(rng.randint(20, 72)):
            i = h[-1]
            opts = [3, 3, 3, 3, 5, 6, 7, 24]
            if k % 4 >= 2:
                opts += [4, 4, 4]
            if i % 2 != p:
                opts += [2, 2]
            h.append(i + rng.choice(opts))
        n = h[-1] + 3 + (h[-1] + 3) % 2
        hs = set(h) | {0, n - 1}
        w = "".join("H" if i in hs else "P" for i in range(n))
        pairs = match(h, p)
        f = optimal("".join("XX" if i % 2 == p else "Y" for i in h))
        assert f == len(pairs)
        g = repack(h, p, pairs)
        joined = bool(k % 2 ^ (k // 4) % 2)
        inner = set(h)
        x = [i for i in h if i % 2 == p]
        dp = [0, 0]
        for i, j in zip(x, x[1:]):
            dp.append(max(dp[-1], dp[-2] + (j - i == 4)))
        four = dp[-1]
        iso = sum(i % 2 != p and not {i - 2, i + 2} & inner for i in h)
        assert cost(h, p) == min(iso, four)
        value = audit(w, g, c, joined)
        assert value >= f - four
        v, claims, _ = construct(w, h, p, pairs, joined)
        assert len(claims) >= f - min(four, iso)
        old = draw(w, g, join_ends=joined)
        if any(s == "R" for s, *_ in old[2]):
            c["old R cases"] += 1
            if not four:
                assert value >= f
                c["old R, no fours"] += 1
    assert c["old R, no fours"] and c["max squares"] >= 2
    print(c)


if __name__ == "__main__":
    check()
