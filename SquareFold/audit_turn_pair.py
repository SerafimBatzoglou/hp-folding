"""Check coordinates, contact claims, both directions and the S67 witness."""

from collections import Counter
from itertools import accumulate, product
from random import Random

from check_joined import adjacent, recount
from hook_pairs import draw, realize
from priced import blocks, both, maximum, units
from selection import eligible
from turn_pair import Turn, moves, improve, run_plan, select


def geometry(t):
    left, right = moves(*t)
    y, x = (0, 0), (1, 0)
    assert (len(left), len(right)) == (t.g + t.h + 4, t.e + t.b)
    for pts in ([y] + left, [x] + right):
        assert all(adjacent(i, j) for i, j in zip(pts, pts[1:]))
    pts = [x, y] + left + right
    assert len(set(pts)) == len(pts) and min(v for u, v in pts) == 0
    u, v = left[-1]
    assert right[-1] == (u+1, v)
    assert all(j < v for i, j in left[:-1] + right[:-1])
    # Direct count over designated H sites, excluding the old rung.
    a = (x, left[-3], left[-1])
    b = (y, left[t.g-1], left[t.g+1], right[t.e-1], right[-1])
    assert sum(adjacent(i, j) for i in a for j in b) >= t.gain + 1


def example(g, h, e, b, k):
    l = list(accumulate([0, 4, 3, 2, g, 2, h, 2, 3, 2, k, 2, 3, 4]))
    steps = [4, 3, 2, e, b, 3, 2, 3, 4]
    end = l[-1] + 3 + sum(steps)
    r = list(accumulate([end] + [-t for t in steps]))
    assert r[-1] == l[-1] + 3
    sites = set(l + r)
    word = "".join("H" if i in sites else "P" for i in range(end+1))
    plan = [(1, l[:2], r[:2]), (-1, r[2:4], l[2:6]),
            (1, l[6:8], r[4:6]), (-1, r[6:8], l[8:12]),
            (1, l[12:], r[8:])]
    return word, plan


def check(w, plan, c, joined=False, turns=True):
    v, trace = realize(w, plan, joined, turns=turns)
    walk, claims = draw(w, trace, joined)
    found = recount(w, walk)
    claimed = {tuple(sorted(edge)) for edge in claims}
    assert len(claims) == len(claimed) == v and claimed <= found
    if joined:
        assert (0, len(w)-1) in found - claimed
    c["walks"] += 1
    c["claims"] += v
    for *_, kind, out in trace:
        if isinstance(kind, Turn):
            c[kind.route, kind.gain] += 1
    return v, len(found)


def repeated(rng, kinds):
    # A and C are two lone partners with far or close centers.
    # D and B are two partner pairs with far or close centers.
    arms = [[], []]
    order = []

    def add(arm, gap):
        arm.append(arm[-1] + gap if arm else 0)

    def odd():
        return rng.choice([3, 3, 3, 5, 9])

    for i, tag in enumerate(kinds):
        a, b = arms[::1 if i % 2 == 0 else -1]
        start, other = len(a), len(b)
        add(a, odd())
        add(a, rng.choice([4, 8]) if tag in "AD" else 2)
        add(b, odd())
        if tag in "BD":
            add(b, 2)
            add(b, rng.choice([2, 4, 10]))
            add(b, 2)
        else:
            add(b, rng.choice([4, 6, 8]))
        order.append((1 if i % 2 == 0 else -1, a[start:], b[other:]))
    end = arms[0][-1] + arms[1][-1] + odd()
    sites = sorted(arms[0] + [end - x for x in arms[1]])
    word = ["P"] * (end + 1)
    for j in sites:
        word[j] = "H"
    u = units(sites, 0)
    weight, pairs = maximum("".join(t for t, _ in u))
    assert weight == 6*len(kinds) + 2*sum(tag in "BD" for tag in kinds)
    plan = [(s, a, [end-j for j in b]) if s == 1 else
            (s, [end-j for j in a], b) for s, a, b in order]
    assert blocks(u, pairs) == plan
    return "".join(word), plan, weight


def literal(sites, p, n):
    # Inspect every X-to-Y switch, in the original circular order.
    if not sites or any(j == i+1 for i, j in zip(sites, sites[1:])):
        return 0
    score = 0
    for k, i in enumerate(sites):
        if i % 2 != p or sites[k-1] % 2 == p:
            continue
        t = sites[k:] + sites[:k]
        a = next(j for j, x in enumerate(t) if x % 2 != p)
        b = next((j for j in range(a, len(t)) if t[j] % 2 == p), len(t))
        if a != 2 or b not in (4, 6):
            return 0
        if b == 4:
            if (t[3]-t[2]) % n < 4:
                return 0
            score += 3
        else:
            if (t[3]-t[2]) % n != 2 or (t[5]-t[4]) % n != 2:
                return 0
            score += 4
    return score


def subsets(w, p, c):
    h = [i for i, t in enumerate(w) if t == "H"]
    n = len(w) + 4 + len(w) % 2
    best = 0
    for mask in range(1 << len(h)):
        sites = [v for j, v in enumerate(h) if mask >> j & 1]
        best = max(best, literal(sites, p, n))
    val, sites = select(w, p)
    assert val == best == literal(sites, p, n)
    plan, value = run_plan(sites, p, n)
    assert value == val
    c["subsets"] += 1 << len(h)
    c["tables"] += 1
    if val:
        assert check(w, plan, c)[0] >= val


def main():
    c = Counter()
    for g, h, e, b in product(range(2, 21, 2), range(3, 26, 2),
                              range(3, 26, 2), range(2, 21, 2)):
        for route, valid in (("low", b == g+2 or (e == 3 and b >= g+6)),
                             ("high", g >= 4 and e+b >= h+4),
                             ("tall", e+b >= 7)):
            if valid:
                geometry(Turn(g, h, e, b, route))
                c["local", route] += 1
    w, plan = example(4, 3, 3, 4, 4)
    sites = [i for i, t in enumerate(w) if t == "H"]
    assert len(w) == 70 and not eligible(sites, 0, 74)
    u = units(sites, 0)
    value, pairs = maximum("".join(t for t, _ in u))
    assert value == 34 and blocks(u, pairs) == plan
    for z in both(plan):
        assert check(w, z, c, turns=False) == (16, 16)
        assert check(w, z, c) == (18, 18)
    assert len(recount(w, improve(w, [(i, 0) for i in range(len(w))]))) >= 18

    rng = Random(67067)
    for i in range(1200):
        g, k = rng.choices([2, 4, 6, 8, 14, 22], k=2)
        h, e = rng.choices([3, 3, 3, 5, 7, 15, 21], k=2)
        b = rng.choice([4, 6, 8, 10, 12, 22])
        w, plan = example(g, h, e, b, k)
        if i % 5 == 1:
            w = "".join("H" if rng.randrange(7) == 0 else t for t in w)
        if i % 2:
            n = len(w)
            w = w[::-1]
            plan = [(-s, [n-1-x for x in xs], [n-1-y for y in ys])
                    for s, xs, ys in plan]
        joined = i % 3 == 1
        if joined:
            w = "HPP" + w + "PPH"
            plan = [(s, [x+3 for x in xs], [y+3 for y in ys]) for s, xs, ys in plan]
        v, count = check(w, plan, c, joined)
        target = 18 if (e >= 5 or b == g+2 or b >= g+6 or
                        (g >= 4 and e+b >= h+4)) else 17
        assert v >= target and count >= v + joined
        check(w, both(plan)[1], c, joined)
    for route in (("tall", 3), ("tall", 4), ("low", 4), ("high", 4)):
        assert c[route]
    for n in range(1, 6):
        for tags in product("ABCD", repeat=n):
            w, plan, weight = repeated(rng, "".join(tags))
            v, _ = check(w, plan, c)
            assert 2*v >= weight
            c["short plans"] += 1
    for i in range(400):
        kinds = "".join(rng.choices("ABCD", k=rng.randrange(6, 44)))
        w, plan, weight = repeated(rng, kinds)
        v, _ = check(w, plan, c)
        assert 2*v >= weight
        c["long plan blocks"] += len(kinds)
    for i in range(800):
        w = "".join(rng.choices("HP", weights=(1+i%4, 3), k=rng.randrange(18, 170)))
        straight = [(j, 0) for j in range(len(w))]
        recount(w, improve(w, straight))
        c["additional random folds"] += 1
    for i in range(320):
        n = rng.randrange(15, 55)
        h = set(rng.sample(range(n), rng.randrange(6, 13)))
        w = "".join("H" if j in h else "P" for j in range(n))
        for p in (0, 1):
            subsets(w, p, c)
    for i in range(120):
        tags = "".join(rng.choices("ABCD", k=rng.randrange(3, 19)))
        w, _, weight = repeated(rng, tags)
        w = "".join("H" if rng.randrange(5) == 0 else t for t in w)
        value, selected = select(w, 0)
        assert 2*value >= weight and value == literal(selected, 0, len(w)+4)
        plan, target = run_plan(selected, 0, len(w)+4)
        assert value == target and check(w, plan, c)[0] >= target
        assert len(recount(w, improve(w, [(j, 0) for j in range(len(w))]))) >= target
        c["noisy plans"] += 1
    print(c)


if __name__ == "__main__":
    main()
