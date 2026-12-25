"""Promotion of an intervening H to a triangle tip. See PROMOTE.md."""

from functools import cache
from rows import ends, hairpin, diamond, outward, score


@cache
def moves(state, kind):
    """kind=0 single, 1 long, 2 pair. Relative indices from the current gap."""
    result = []
    for side in (0, 1):
        for left, right in (((0, 0),), ((-1, 0), (0, 1)), ((-1, 1),))[kind]:
            if state[side] > left:
                continue
            new = [max(-1, v - 1) for v in state]
            new[side] = right
            result.append((tuple(new), side, left))
    return result


def plan(gaps):
    """Maximum number of promotions in the marked suffix of a positive word."""
    tables = [{(1, 0): (0, None)}]
    for i, n in enumerate(gaps):
        current = {}
        for count in (1, 2):
            if count == 2 and (not i or min(n, gaps[i - 1]) > 1):
                continue
            kind = 2 if count == 2 else int(n > 1)
            for state, (old, link) in tables[i + 1 - count].items():
                for new, side, left in moves(state, kind):
                    val = old + (count == 2)
                    if new not in current or val > current[new][0]:
                        current[new] = val, (side, left, count, link)
        tables.append(current)
    val, link = max(tables[-1].values(), key=lambda t: t[0])
    actions = []
    while link is not None:
        side, left, count, link = link
        actions.append((side, left, count))
    return val, actions[::-1]


def lower(a, b):
    """From (0,0) to (1,0), omitting both endpoints. The H is (0,-1)."""
    assert min(a, b) == 1
    k = a // 2 + 1
    sites = [(-1, -i) for i in range(1, k + 1)]
    sites.extend((0, -i) for i in range(1 + a - k, 1, -1))
    sites.append((0, -1))
    sites.extend((0, -1 - i) for i in range(1, b // 2 + 1))
    sites.extend((1, -i) for i in range(b - b // 2, 0, -1))
    return sites


def interior(part, side, left):
    if len(part) == 1:
        return outward(left + side if part[0] > 1 else 0, part[0], down=not side)
    a, b = part
    if not side:
        return lower(a, b)
    return [(1 - x, -y) for x, y in reversed(lower(b, a))]


def promoted(w):
    """An optional fold. Use the original rhombus if a suffix gap is zero."""
    start, gaps, tail = ends(w)
    if len(gaps) < 3 or 0 in gaps[3:]:
        return diamond(w)
    p = start + 4 + sum(gaps[:3])
    path = diamond(w[:p])
    y = 1
    i = 3
    for side, left, count in plan(gaps[3:])[1]:
        path.extend(
            (1 + v, y + u) for u, v in interior(gaps[i : i + count], side, left)
        )
        i += count
        y += 1
        path.append((1, y))
    path.extend((1, y + j) for j in range(1, tail + 1))
    return path


def solve(w):
    return max(
        (hairpin(w), hairpin(w[::-1])[::-1], promoted(w), promoted(w[::-1])[::-1]),
        key=lambda p: score(w, p),
    )
