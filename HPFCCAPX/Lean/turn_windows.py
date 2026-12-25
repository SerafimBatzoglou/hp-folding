"""Adversarial check of the local matching conventions in TURN_PROOF.md.

Every vertex in the window must be paired. Either side may use a
partner just outside, with no condition on the remaining exterior.
"""
from itertools import product


def windows(n, offset):
    interior = frozenset(product(range(2), range(n)))

    def neighbors(v):
        side, i = v
        yield (side, i-1)
        yield (side, i+1)
        for j in (i-1, i, i+1):
            if abs(2*(j-i) + (1-2*side)*offset) <= 1:
                yield (1-side, j)

    def visit(todo, used, bonds):
        if not todo:
            yield bonds
            return
        a = min(todo)
        for b in neighbors(a):
            if b not in used:
                yield from visit(todo.difference((a, b)), used.union((a, b)),
                                 bonds + (tuple(sorted((a, b))),))

    yield from visit(interior, frozenset(), ())


def check(n, offset, bonds):
    turns = [set(), set()]
    through = []
    open_ends = 0
    for (s, i), (r, j) in bonds:
        if s == r:
            turns[s].add(i)
        elif 0 <= i < n and 0 <= j < n:
            through.append((i, j))
        if min(i, j) < 0 or max(i, j) >= n:
            open_ends += 1
    a, b = turns
    if offset == 0:
        def match(i, j):
            return j == i or j == i-1
    else:
        def match(i, j):
            return abs(2*(j-i) + offset) == 1
    pairs = sorted((i, j) for i in a for j in b if match(i, j))
    for i in a:
        if 0 <= i < n-1:
            assert sum(k == i for k, _ in pairs) == 1
    for j in b:
        if 0 <= j < n-1:
            assert sum(k == j for _, k in pairs) == 1
    for (i, j), (u, v) in zip(pairs, pairs[1:]):
        assert i < u and j < v
    through.sort()
    for (i, j), (u, v) in zip(through, through[1:]):
        assert i < u and j < v and u-i == v-j and (u-i) % 2
        for starts, left, right in ((a, i, u), (b, j, v)):
            assert {t for t in starts if left < t < right} == set(range(left+1, right, 2))
    return open_ends > 0, bool(a and b and not through), max(0, len(through)-1)


if __name__ == "__main__":
    checked = opened = all_turn = gaps = 0
    for n in range(1, 10):
        for offset in (-1, 0, 1):
            for bonds in windows(n, offset):
                boundary, only, count = check(n, offset, bonds)
                checked += 1
                opened += boundary
                all_turn += only
                gaps += count
    print(f"{checked} windows, {opened} with exterior partners, "
          f"{all_turn} with turns on both sides and no internal through, {gaps} gaps")
