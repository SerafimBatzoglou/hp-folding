"""Literal S69 subset optima, independent arm checks and adversarial plan tests."""

from collections import Counter
from itertools import product
from random import Random

from check_joined import adjacent, recount
from hook_pairs import draw, realize, routes
from one_turn import Solo
from priced import both, blocks, maximum, units
from selection import eligible
from side import bound, fold, frontier


def local(c):
    for d, e, r in product(range(3, 44, 2), range(3, 44, 2), range(2, 43, 2)):
        a, b = routes(1, d, e, r, "side")
        assert len(a) == d and len(b) == e+r
        x, y = (1, 0), (0, 0)
        assert len({x, y, *a, *b}) == 2+d+e+r
        for arm in ([y]+a, [x]+b):
            assert all(adjacent(i, j) for i, j in zip(arm, arm[1:]))
        assert all(0 < j <= 3 or (j == 0 and i > 1) for i, j in a+b)
        assert adjacent(x, b[e-1]) and adjacent(a[-1], b[-1])
        assert a[-1] == (0, 3) and b[-1] == (1, 3)
        assert all(j < 3 or i >= 0 and (r > 2 or i <= 1) for i, j in a+b)
        c["local"] += 1


def legal(h, p, n):
    if not h or h[0]+n-h[-1] < 3 or any(j-i < 2 for i,j in zip(h, h[1:])):
        return False
    y = [i for i in h if i%2 != p]
    if not y or len(y) == len(h):
        return False
    doubled = h + [i+n for i in h]
    defects = 0
    for a, b in zip(y, y[1:]+[y[0]+n]):
        x = [i for i in doubled if a < i < b]
        short = [k for k in range(1, len(x)) if x[k]-x[k-1] == 2]
        if short:
            if len(short) != 1 or short[0] not in {1, len(x)-1}:
                return False
            defects += len(x) > 2
    return defects <= 1


def subsets(w, p, join, c):
    n = len(w) if join else len(w)+4+len(w)%2
    h = [i for i, a in enumerate(w) if a == "H"]
    best = {}
    for mask in range(1 << len(h)):
        a = [j for k, j in enumerate(h) if mask >> k & 1]
        if legal(a, p, n):
            x = sum(j%2 == p for j in a)
            best[x] = max(best.get(x, 0), len(a)-x)
    found = frontier(w, p, join)
    assert best == {x:y for x, (y, _) in found.items()}, (w, p, join)
    for x, (y, trace) in found.items():
        a = []
        while trace:
            i, trace = trace
            a.append(i)
        a.reverse()
        assert legal(a, p, n) and len(a) == x+y and sum(j%2 == p for j in a) == x
        assert all(w[j] == "H" for j in a)
        c["outside S66"] += not eligible(a, p, n)
        c["traces"] += 1
    c["tables"] += 1
    c["subsets"] += 1 << len(h)


def directed(n, plan):
    # A short advance may only be followed by a switch or a hooked X gap.
    # In the targeted plans an intermediate Y is explicitly inserted.
    for s, xs, _ in plan:
        for i, j, k in zip(xs, xs[1:], xs[2:]):
            if s*(j-i)%n == 2 and s*(k-j)%n < 6:
                return False
    return True


def physical(w, plan, target, c, join=False):
    v, m = realize(w, plan, join, turns=True)
    walk, claims = draw(w, m, join)
    found = recount(w, walk)
    raw = {tuple(sorted(t)) for t in claims}
    assert len(raw) == len(claims) == v and raw <= found
    if join:
        assert (0, len(w)-1) in found-raw
    assert v >= target, (w, plan, target, v)
    c["side move"] += sum(t[-2] == "side" for t in m)
    c["S68"] += sum(isinstance(t[-2], Solo) for t in m)
    c["walks"] += 1
    c["claims"] += v
    return v, len(found)


def make(rng, letters, join, noise):
    arms = [[], []]
    order = []
    target = 0

    def put(a, k):
        a.append(a[-1]+k if a else 0)
        return a[-1]

    def odd():
        return rng.choice([3, 3, 3, 5, 9])

    for j, row in enumerate(letters):
        s = (-1)**j
        left, right = arms[::s]
        xs, ys = [], []
        short = False
        for k, tag in enumerate(row):
            if k and short:
                put(left, odd())
                gap = odd()
            elif k:
                gap = rng.choice([2, 2, 4, 8])
            else:
                gap = odd()
            xs.append(put(left, gap))
            short = gap == 2
            ys.append(put(right, odd() if not k else rng.choice([2, 4, 6, 10])))
            if tag == "S":
                ys.append(put(right, 2))
            target += 3 + (tag == "S")
        order.append((s, xs, ys))
    end = arms[0][-1] + arms[1][-1] + odd()
    a = 3 if join else 0
    h = {i+a for i in arms[0]} | {end-i+a for i in arms[1]}
    if join:
        h.update([0, end+6])
    w = "".join("H" if i in h or (noise and rng.randrange(9) == 0) else "P"
                for i in range(end+1+2*a))
    plan = [(s, [i+a for i in x], [end-i+a for i in y]) if s == 1 else
            (s, [end-i+a for i in x], [i+a for i in y]) for s,x,y in order]
    return w, plan, target//2


def main():
    c, rng = Counter(), Random(69069)
    local(c)
    for i in range(320):
        n = rng.randrange(9, 23)*2
        h = set(rng.sample(range(n), rng.randrange(6, 12)))
        if i%2:
            h.update([0, n-1])
        w = "".join("H" if k in h else "P" for k in range(n))
        for p in (0, 1):
            subsets(w, p, bool(i%2), c)
    for k in range(1200):
        letters = [rng.choice(["L", "S", "LL", "SS", "LS", "SL", "LSS", "SSL",
                               "".join(rng.choices("LLS", k=rng.randrange(4, 11)))])
                   for _ in range(rng.randrange(2, 11))]
        w, plan, target = make(rng, letters, k%3 == 0, k%5 == 0)
        assert directed(len(w), plan)
        physical(w, plan, target, c, k%3 == 0)
    for k in range(500):
        h = [rng.randrange(2)]
        blocks_count = rng.randrange(2, 8)
        special = rng.randrange(blocks_count)
        for j in range(blocks_count):
            for _ in range(rng.randrange(3)):
                h.append(h[-1]+rng.choice([2, 4]))
            h.extend([h[-1]+3, h[-1]+5])
            if j == special:
                h.append(h[-1]+4)
            h.append(h[-1]+3)
        n = h[-1]+1
        w = "".join("H" if i in h else "P" for i in range(n))
        if k%2:
            w = w[::-1]
            h = [n-1-i for i in h[::-1]]
        p = 1-h[0]%2
        assert legal(h,p,n+4+n%2)
        assert not eligible(h,p,n+4+n%2)
        u = units(h,p)
        x = sum(t == "X" for t, _ in u)
        total, pairs = maximum("".join(t for t, _ in u))
        plan = blocks(u, pairs)
        assert max(physical(w, z, 0, c)[0] for z in both(plan)) >= total//2
        assert len(recount(w, fold(w,h,p))) >= bound(x,len(h)-x)
        c["exceptional inputs"] += 1

    w = "HPPPHPPHPHPPPHPHPPHPPHPHPPPHPHPPHPPPHPPHPPPHPPHPHPPHPPHPHPPHPPPH"
    u = units([i for i, a in enumerate(w) if a == "H"], 0)
    weight, pairs = maximum("".join(a for a, _ in u))
    assert weight == 31 and len(w) == 64
    for z in both(blocks(u, pairs)):
        assert physical(w, z, 15, c) == (15, 15)
    assert c["side move"] and c["S68"]
    for x in range(17, 161):
        last = 0
        for y in range(1, 161):
            v = bound(x,y)
            assert v >= last
            last = v
            m = min(x,y)
            assert v >= (3*m+3)//4
            if m >= 17 and x != y:
                assert v >= (3*m+6)//4
            c["count pairs"] += 1
    print(c)


if __name__ == "__main__":
    main()
