"""Route adjacent pairs in a triangular plane into the outward FCC half-space."""

from collections import deque


def exits(p):
    x, y = p
    return {p, (x-1, y), (x, y-1)}


class Obstruction(ValueError):
    """A deficient matching for this layer of the recursive construction."""

    def __init__(self, depth, requests, available):
        super().__init__(f'At depth {depth}, {len(requests)} pairs have only '
                         f'{len(available)} optional targets')
        self.depth = depth
        self.requests = frozenset(requests)
        self.available = frozenset(available)


def assign(options, depth=0):
    """Find a matching, or return a minimal Hall witness by exception."""
    owner, target = {}, {}
    for root in options:
        todo = deque([root])
        seen = {root}
        via = {}
        while todo:
            i = todo.popleft()
            for t in options[i]:
                if t in via:
                    continue
                via[t] = i
                if t not in owner:
                    while True:
                        i = via[t]
                        owner[t] = i
                        prior = target.get(i)
                        target[i] = t
                        if i == root:
                            break
                        t = prior
                    break
                j = owner[t]
                if j not in seen:
                    seen.add(j)
                    todo.append(j)
            else:
                continue
            break
        else:
            raise Obstruction(depth, seen, via)
    return target


def common_layer(active, depth=0):
    """The keys are route indices. Entries are (left, right, remaining size)."""
    common = {}
    ends = {}
    for i, (a, b, m) in active.items():
        if m < 3:
            continue
        u, v = exits(a), exits(b)
        common[i], = u & v
        if m >= 4:
            ends[i] = u, v
    reserved = set(common.values())
    options = {i: sorted((u | v)-reserved) for i, (u, v) in ends.items()}
    extra = assign(options, depth)
    result = {}
    for i, t in extra.items():
        c = common[i]
        a, b = (t, c) if t in ends[i][0] else (c, t)
        result[i] = a, b, active[i][2]-2
    return {i: c for i, c in common.items() if i not in extra}, result


def layer(active, depth=0):
    """Use a translation if the pairs ending with a middle site permit it."""
    moves = {(0, 0), (-1, 0), (0, -1)}
    tops = {}
    for i, (a, b, m) in active.items():
        if m == 3:
            c, = exits(a) & exits(b)
            tops[i] = c
            moves &= {(c[0]-p[0], c[1]-p[1]) for p in (a, b)}
            if not moves:
                return common_layer(active, depth)
    dx, dy = max(moves)

    def shift(p):
        return p[0]+dx, p[1]+dy

    return tops, {i: (shift(a), shift(b), m-2)
                  for i, (a, b, m) in active.items() if m >= 4}


def guaranteed(pairs):
    """Sufficient test on valid disjoint pairs. Lengths count both endpoints."""
    pairs = list(pairs)
    directions = {}
    for a, b, m in pairs:
        if m % 2:
            p, q = sorted((a, b))
            directions.setdefault(m, set()).add((p[0]-q[0], p[1]-q[1]))
    bad = [m for m, d in directions.items() if len(d) == 3]
    if not bad:
        return True
    k = min(bad)
    return sum(m >= k for _, _, m in pairs) <= 20 or sum(m > k for _, _, m in pairs) <= 9


def route(pairs):
    """Return a list of paths. Both endpoints count toward the specified size.

    Input is an iterable of (a, b, m) with disjoint adjacent planar pairs.
    The returned triples are in the oblique coordinates of fold.py.
    Only the two endpoints of each path touch height zero.
    """
    active = {}
    used = set()
    for i, (a, b, m) in enumerate(pairs):
        if not isinstance(m, int) or m < 2 or a in used or b in used:
            raise ValueError('Need disjoint pairs of length at least two')
        if len(exits(a) & exits(b)) != 1:
            raise ValueError('Entrances must be neighbors')
        used.update((a, b))
        active[i] = a, b, m
    n = len(active)
    left, right = [[] for _ in range(n)], [[] for _ in range(n)]
    depth = 0
    while active:
        for i, (a, b, _) in active.items():
            left[i].append((*a, depth))
            right[i].append((*b, depth))
        tops, active = layer(active, depth)
        depth += 1
        for i, c in tops.items():
            left[i].append((*c, depth))
    return [x+y[::-1] for x, y in zip(left, right, strict=True)]
