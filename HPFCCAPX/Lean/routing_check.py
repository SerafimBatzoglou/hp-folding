"""Trace actual FCC sites, with both endpoint orders independently permuted."""

from itertools import permutations, product


def cart(x, y, z):
    return x+y+z, y-z, x


def approach(points, index, side, wrong):
    # Use the reduced scale B = 1. Walk from an interior tip to the exit
    # plane, then to the corner at Y = 40, Z = 41 + index.
    y, z = points[index]
    order = sorted(range(len(points)), key=lambda j: points[j][0], reverse=not wrong)
    rank = order.index(index)+1
    start = 30 - (y + 2*z) % 11
    for x in range(start, 31+rank):
        yield side*x, y, z
    for h in range(y+1, 41):
        yield side*(30+rank), h, z
    for v in range(z+1, 42+index):
        yield side*(30+rank), 40, v


def full_path(right, left, amount):
    u, _, z = right[-1]
    v, _, w = left[-1]
    assert z == w
    # Compute excess relative to rising by one step on both sides.
    extra = amount - (len(right)+len(left)+u-v)
    assert extra >= 0
    delta = extra % 2
    top = 41 + (extra+1)//2
    path = (right + [(u, y, z) for y in range(41, top+1-delta)]
            + [(x, top, z) for x in range(u-1, v-1, -1)]
            + [(v, y, z) for y in range(top-1, 40, -1)] + left[::-1])
    assert len(path) == amount+1
    return path, delta


def check(p, q, amount, wrong=False):
    seen = set()
    diagonals = 0
    for i in range(len(p)):
        right = list(approach(p, i, 1, wrong))
        left = list(approach(q, i, -1, wrong))
        path, delta = full_path(right, left, amount)
        diagonals += delta
        prev = None
        small = {u for u in right + left if abs(u[0]) <= 30}
        assert {x for x in path if abs(x[0]) <= 30 and x[1] <= 40} == small
        assert path[0][1:] == p[i] and path[-1][1:] == q[i]
        for u in path:
            point = cart(*u)
            assert sum(point) % 2 == 0
            if point in seen:
                raise ArithmeticError(("shared site", point))
            seen.add(point)
            if prev is not None:
                assert sum((a-b)**2 for a, b in zip(point, prev)) == 2
            prev = point
    return len(seen), diagonals


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    # Two tips on a common Z and two on a common Y, including the
    # extreme legal values -30 and 29 for both coordinates.
    tips = ((-30, -30), (29, -30), (-30, 29), (0, 0))
    cases = list(permutations(tips))
    total = changed = 0
    for i, (p, q) in enumerate(product(cases, repeat=2)):
        count, parity = check(p, q, 1000+i%2)
        total += count
        changed += parity
    count, parity = check(tips, tips[::-1], 100000)
    total += count
    changed += parity
    joins = 4*(len(cases)**2+1)
    assert 0 < changed < joins
    for bad in ("wrong rank", "duplicate tip"):
        try:
            check(tips if bad == "wrong rank" else (tips[0],)*4,
                  tips, 1000, wrong=bad == "wrong rank")
        except ArithmeticError:
            continue
        raise AssertionError(f"negative control passed: {bad}")
    print(f"{joins} joins, {total} sites, {changed} diagonal corrections, 2 controls caught")
