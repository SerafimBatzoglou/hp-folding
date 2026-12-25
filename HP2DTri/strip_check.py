"""Geometry, local gain and whole-word regression for STRIP.md."""

from itertools import product
from strip import layouts, moves, pending, column, plan, interior, score
from rows import bounds
from checks import audit


def text(g):
    return "H" + "".join("P" * x + "H" for x in g)


def geometry():
    n = 0
    for m in range(1, 5):
        for g in product((0, 1, 2, 3, 4, 17), repeat=m):
            w = tuple(min(i, 2) for i in g)
            for rule in layouts(w):
                if rule is None:
                    continue
                l, r, start, end, k = rule
                for s in (0, 1):
                    sites = interior(g, s, l)
                    hw = text(g)
                    audit(hw, [(0, 0)] + sites + [(1, 0)])
                    sign = 2 * s - 1
                    assert all(y * sign > 0 and l <= x - s <= r for x, y in sites)
                    tips = [
                        x - s
                        for (x, y), a in zip(sites, hw[1:-1])
                        if a == "H" and y == sign
                    ]
                    assert len(tips) == m - 1 == k
                    assert tips == list(range(l + 1 - start, r + end))
                    n += 1
    print(n, "physical interiors")


def check_moves(options=moves, route=interior):
    # Recover all counted edges as explicit pairs. Prior and next stations
    # are included here. The end deduction is checked on full walks below.
    states = tuple(product(range(-1, 2), range(2)))
    n = 0
    for m in range(1, 5):
        for w in product(range(3), repeat=m):
            for state in product(states, repeat=2):
                for new, r, s, l in options(state, w):
                    sites = route(w, s, l)
                    if sites:
                        assert all(u - s >= state[s][0] for u, v in sites)
                    flags = []
                    for side in range(2):
                        x, h = state[side]
                        if h:
                            flags.append((x - 1 + side, 2 * side - 1))
                    extra = [p for p, a in zip(sites, text(w)[1:-1]) if a == "H"]
                    spine = [(x, 0) for x in range(-1, 3)]
                    seen = set(spine + flags)
                    edges = 0
                    for x, y in extra:
                        assert (x, y) not in seen
                        edges += sum(
                            max(abs(x - u), abs(y - v), abs(x - y - u + v)) == 1
                            for u, v in seen
                        )
                        seen.add((x, y))
                    assert edges >= r + len(extra)
                    for side, (j, f) in enumerate(new):
                        sign = 2 * side - 1
                        assert all(x - side <= j for x, y in sites if y * sign > 0)
                        assert not f or (j + side, sign) in seen
                    assert sum(t == (1, 1) for t in new) == pending(new)
                    n += 1
    print(n, "transitions")


def check_word(w, g):
    p = column(w)
    v = audit(w, p)
    credit, _ = plan(g)
    assert v >= sum(i > 0 for i in g) + credit
    assert score(w, p) == v
    assert 5 * v >= 3 * bounds(w)[2] - 20


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    geometry()
    check_moves()
    tested = 0
    for i in range(10):
        for g in product(range(3), repeat=i):
            check_word(text(g), g)
            tested += 1
    for g in product((0, 1, 2, 5, 8), repeat=6):
        check_word("PPP" + text(g) + "P", g)
        tested += 1
    print(tested, "whole walks")
