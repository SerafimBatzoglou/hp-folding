"""Direct cuts, terminal losses, geometric witnesses and the maximum score."""

from collections import Counter
from itertools import product
from random import Random
from check_joined import recount
from ledger import count
from marked import (account, credit, gaps, inventory, label, marked, periodic,
                    plan, product_bound)
from sparse import ceiling, realize


def check(w, c, compare):
    circle, x, y = inventory(w)
    a, m = len(x), len(y)
    if not m:
        return
    n = len(circle)
    h = [i for i, z in enumerate(w) if z == "H"]
    u = sum(w[i:i + 2] == "HH" for i in h)
    lx, ly = gaps(circle, x, 1), gaps(circle, y, -1)
    fx, fy = periodic(lx), periodic(ly)
    bad = {(x[i], y[j]) for i in range(a) for j in range(m) if fx[i] or fy[j]}
    full = sum(credit(t, b) for t in lx for b in ly)
    value, pairs, ops = plan(w)
    assert len(recount(w, realize(len(w), pairs, ops))) >= value
    assert value >= product_bound(w)
    best = 0
    seen = set()
    missed = charged = caps = total = 0
    for cut in range(a + m):
        seq = h[cut:] + h[:cut]
        left = [i for i in seq[:m] if i % 2 == x[0] % 2]
        right = [i for i in seq[m:][::-1] if i % 2 == y[0] % 2]
        assert len(left) == len(right)
        p = list(zip(left, right))
        assert not seen.intersection(p)
        seen.update(p)
        if not p:
            continue
        types = []
        for (i, j), (k, l) in zip(p, p[1:]):
            types.append((label(circle, i, k, 1), label(circle, j, l, -1)))
        d, k = account(types)
        assert d <= sum(pair in bad for pair in p[:-1])
        charged += d
        missed += k
        covalent = sum(abs(i - j) == 1 for i, j in p)
        caps += covalent
        low = 3 * len(p) - 1 - 2 * covalent + k - d
        score, _ = count(circle, p)
        assert 2 * score >= low
        total += low
        best = max(best, score)
        c["nonempty cuts"] += 1
        c["positive credit"] += k > 0
        c["overflow"] += d > 0
    assert len(seen) == a * m and caps == u
    assert charged <= len(bad)
    assert 0 <= full - missed <= min(4 * u, 4 * (a + m))
    assert 2 * (a + m) * value >= total
    assert value >= best
    c["walks"] += 1
    c["rungs"] += len(seen)
    c["unbalanced"] += a > m
    if compare:
        # Test every interval and every prefix of that interval explicitly.
        direct = 0
        for i in x:
            for j in y:
                p = []
                end = (j - i) % n
                ax = sorted(x, key=lambda t: (t - i) % n)
                ay = sorted(y, key=lambda t: (j - t) % n)
                for r, s in zip(ax, ay):
                    if (r - i) % n + (j - s) % n >= end:
                        break
                    p.append((r, s))
                    direct = max(direct, count(circle, p)[0])
                    c["prefixes"] += 1
        assert value == direct

    g = (3 * ceiling(w) + 7) // 8
    q = (2 * g + 2) // 3
    if m < 3:
        return
    s = 3 * q // 2 - g
    if a < m + 4 and (1 + s) * (m * a - (q - 1) * (m + a)) <= u:
        return
    def ok(z, tagged):
        for i in range(len(z)):
            t = 0
            for k in (z * 2)[i:i + q - 1]:
                t += (-1 if k >= 4 else 1 - (k & 1) - (k >> 1) if tagged else 1)
                if t > 2:
                    return False
        return True
    if all(ok(z, True) for z in (lx, ly)):
        c["interval passes"] += 1
        c["new interval passes"] += any(not ok(z, False) for z in (lx, ly))
        if (1 + s) * (m * a - (q - 1) * (m + a)) > u:
            assert value >= g
        elif m >= 17:
            assert u >= 2 * g + 1


def main():
    c = Counter()
    for n in range(1, 13):
        for bits in product("HP", repeat=n):
            check("".join(bits), c, n <= 10)
    print(c, flush=True)
    rng = Random(44321)
    for _ in range(350):
        f = rng.uniform(.1, .98)
        w = "".join("H" if rng.random() < f else "P" for _ in range(rng.randint(60, 160)))
        check(w, c, False)
    print(c)


if __name__ == "__main__":
    main()
