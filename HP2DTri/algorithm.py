"""Polynomial 3/5 construction for triangular HP folding. See ENDS.md."""

from caps import offers, interior as cap_path
from deep import moves, interior
from strip import pending
from rows import ends


def join(s, q, k):
    """Close a nonempty central strip with k final gaps in a turned cap."""
    if not k:
        return -pending(s)
    bonus = 0
    for (x, f), (y, g) in zip(s, q[::-1]):
        if x + y > 0:
            return None
        bonus += int(x + y == 0 and f and g)
    return bonus


def plan(gaps):
    """Maximize extra H edges, with one H edge per gap already credited."""
    flags = tuple(min(n, 2) for n in gaps)
    n = len(flags)
    starts = [{} for _ in range(n + 1)]
    tables = [{} for _ in range(n + 1)]
    best = -1
    for k, s, v, tiles in offers(flags):
        if k == n:
            pay = v - s.count((1, 1))
            if pay > best:
                best, result = pay, (tiles, [], None)
        else:
            starts[k][s] = (v, (tiles,))
    for j in range(n):
        for table in (starts[j], tables[j]):
            for s, (v, link) in table.items():
                for i in range(j + 1, min(n, j + 4) + 1):
                    for t, r, side, left in moves(s, flags[j:i]):
                        if t not in tables[i] or v + r > tables[i][t][0]:
                            tables[i][t] = (v + r, (link, (j, i, side, left)))
    for k, q, pay, tiles in offers(flags[::-1]):
        for s, (v, link) in tables[n - k].items():
            r = join(s, q, k)
            if r is None or v + pay + r <= best:
                continue
            best = v + pay + r
            groups = []
            while len(link) == 2:
                link, group = link
                groups.append(group)
            result = link[0], groups[::-1], tiles
    return best, result


def fold(w):
    """Return the lattice points in chain order for an arbitrary HP string."""
    a, gaps, b = ends(w)
    if not gaps:
        return [(x, 0) for x in range(len(w))]
    _, (first, groups, last) = plan(gaps)
    k = groups[0][0] if groups else len(gaps)
    path = cap_path(first, gaps[:k], a)
    for u, (i, j, side, l) in enumerate(groups):
        path.extend((u + x, y) for x, y in interior(gaps[i:j], side, l))
        path.append((u + 1, 0))
    final = gaps[groups[-1][1] :] if groups else []
    end = cap_path(last, final[::-1], b)
    path.extend((len(groups) - x, -y) for x, y in reversed(end[:-1]))
    return path
