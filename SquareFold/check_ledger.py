"""Independent check of the two-step inequalities and of the physical codes."""

from itertools import combinations, product
from random import Random
from ledger import balanced, draw, inventory, ledger, transitions
from check_tiles import check
from strip import score

# S is the fifth label. Label 5 adds the middle H on short gaps.
flags = [(0, 0), (1, 0), (0, 1), (1, 1), (0, 0), (0, 0)]
values = [0, 1, 1, 2, -2]
bar = [0, 2, 1, 3, 4]
phi = [
    [0, 1, -1, 0, 0],
    [1, 4, 0, 3, 1],
    [-1, 0, 4, 3, 1],
    [0, 3, 3, 4, 2],
    [0, 1, 1, 2, 4],
]


def options(t, clear):
    a, b = t
    u, w = flags[a]
    v, x = flags[b]
    l, r = clear
    if r and (l or a >= 4):
        yield (False, b >= 4), 1 + w + v
    if l and (r or b >= 4):
        yield (a >= 4, False), 1 + u + x
    if max(t) < 4:
        yield (True, True), u * v + w * x
    # A long side ends clear iff the lower loop was used.
    left = [(True, 0)] if a >= 4 else [(False, u)] + [(True, w)] * l
    right = [(True, 0)] if b >= 4 else [(False, v)] + [(True, x)] * r
    for (h, s), (k, y) in product(left, right):
        yield (h, k), s + y + int(s or a == 5) * int(y or b == 5)


def certificate():
    T = list(product(range(5), repeat=2))
    fresh = (True, True)

    def reverse(t):
        return tuple(bar[i] for i in t)

    def target(t):
        return 2 + sum(values[c] for c in t)

    def potential(t):
        return phi[t[0]][t[1]]

    def first(t):
        return max(z for mask, z in options(t, fresh) if mask == fresh)

    def last(t):
        return max(z for mask, z in options(t, fresh))

    def two(t, u):
        return max(
            x + y
            for mid, x in options(t, fresh)
            for end, y in options(u, mid)
            if end == fresh
        )

    for t in T:
        assert 2 * (first(t) + last(reverse(t))) >= target(t) + potential(t)
        assert 2 * (last(t) + first(reverse(t))) >= target(t) - potential(t)
        for u in T:
            assert 2 * (two(t, u) + two(reverse(u), reverse(t))) >= target(t) + target(
                u
            ) + potential(u) - potential(t)
        for f in range(4):
            theory = set(options(t, (bool(f & 1), bool(f & 2))))
            code = {((bool(g & 1), bool(g & 2)), z) for g, z, _ in transitions(*t, f)}
            assert theory == code
    print("625 two-step, 50 endpoint inequalities and 100 move sets")


def physical():
    total = 0
    for d, e in product(range(2, 20, 2), repeat=2):
        for a, b, f in product(
            [4, 5] if d == 2 else range(4), [4, 5] if e == 2 else range(4), range(4)
        ):
            for g, z, k in transitions(a, b, f):
                op = draw(d, e, k)
                assert len(op.left) == d and len(op.right) == e and op.free == g
                check(op, f)
                sites = set()
                for label, path in ((a, [(0, 0)] + op.left), (b, [(1, 0)] + op.right)):
                    sites.update([path[0], path[-1]])
                    if label == 5:
                        sites.add(path[1])
                    if flags[label][0]:
                        sites.add(path[1])
                    if flags[label][1]:
                        sites.add(path[-2])
                edges = sum(
                    abs(x - i) + abs(y - j) == 1
                    for (i, j), (x, y) in combinations(sites, 2)
                )
                assert (
                    edges
                    - 2
                    - sum(flags[a])
                    - sum(flags[b])
                    - 2 * (int(a == 5) + int(b == 5))
                    >= z
                )
                total += 1
    print(total, "physical moves")


def direct(w):
    sel = balanced(w)
    m = len(sel) // 2
    b = inventory(sel)
    v = score(w, ledger(w))
    assert 4 * v >= 3 * m + b - 7
    if len(w) <= 12:
        x, y = sorted(
            ([i for i, c in enumerate(w) if c == "H" and i % 2 == p] for p in (0, 1)),
            key=len,
        )
        assert len(x) == m
        assert b == max(inventory(x + list(z)) for z in combinations(y, m))


def run():
    certificate()
    physical()
    for n in range(13):
        for w in product("HP", repeat=n):
            direct("".join(w))
    rng = Random(42)
    for _ in range(1000):
        direct("".join(rng.choices("HP", k=rng.randrange(13, 140))))
    print("8191 short words with exhaustive subset optimization and 1000 random words")


if __name__ == "__main__":
    run()
