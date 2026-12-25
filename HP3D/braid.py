"""Two strands sharing the two rows of an FCC sheet. See BRAID.md."""

from functools import cache
from itertools import product, permutations
from math import isqrt

import bend_sheet
from bend_sheet import RATIO, passes, upper
from fold import STEPS, bridge, diff, gap, score, split
import shells


def adjacent(a, b):
    return diff(a, b) in STEPS


def layouts(n, left, right, middle):
    # Each path consumes n gaps and visits distinct intermediate stations.
    for choices in product((False, True), repeat=n-1):
        for order in permutations(middle, sum(choices)):
            yield (left, *(order[sum(choices[:j])] if b else None
                           for j, b in enumerate(choices)), right)


def sections(stations):
    i = 0
    for j, p in enumerate(stations):
        if j and p is not None:
            yield i, j
            i = j


def tips(m, a, b, free):
    if not m:
        if adjacent(a, b):
            yield ()
        return
    for p in free:
        if not adjacent(a, p):
            continue
        if m == 1:
            if adjacent(p, b):
                yield (p,)
        else:
            for q in free:
                if (p[0] == q[0] or p[2] == q[2]) and adjacent(p, q) and adjacent(q, b):
                    yield p, q


def assign(demands, slots):
    if not demands:
        return ()
    for t in tips(*demands[0], slots):
        rest = assign(demands[1:], [v for v in slots if v not in t])
        if rest is not None:
            return (t,)+rest
    return None


@cache
def rules(a, b, start, left=False, right=False):
    """Minimum holes per ending permutation. Input gaps truncated to 2."""
    k = (len(a)+len(b))//2
    assert 1 <= k <= 2 and 2*k == len(a)+len(b) and a and b
    slots = [(x, -1, q) for x in range(1-left, k+1+right) for q in (0, 1)]
    mid = [(1, 0, q) for q in (0, 1)] if k == 2 else []
    out = []
    for end in (start, 1-start):
        best = 3
        for u in layouts(len(a), (0, 0, start), (k, 0, end), mid):
            spare = [p for p in mid if p not in u]
            for v in layouts(len(b), (0, 0, 1-start), (k, 0, 1-end), spare):
                holes = u.count(None)+v.count(None)
                if holes >= best:
                    continue
                todo = [(sum(gs[i:j])+j-i-1, st[i], st[j])
                        for gs, st in ((a, u), (b, v)) for i, j in sections(st)]
                plan = assign(todo, slots)
                if plan is not None:
                    best = holes
                    rule = (u, v, plan)
        if best < 3:
            out.append((end, best, rule))
    return tuple(out)


def pair(a, b, drift=2):
    """Minimize holes, closing both rows with their original order."""
    n = len(a)
    assert n == len(b) and n and drift >= 0
    first, last = (0, 0, 0), (n, 0, 0)
    cost, prev = {first: 0}, {}
    A, B = (tuple(min(2, m) for m in gs) for gs in (a, b))
    for x in range(n):
        d = min(x, n-x, drift)
        for offset in range(-d, d+1):
            i, j = x+offset, x-offset
            for bit in (0, 1):
                here = x, offset, bit
                if here not in cost:
                    continue
                for k, f in ((1, 0), (2, 0), (2, -1), (2, 1)):
                    y, e = x+k, offset+f
                    if y+abs(e) > n or abs(e) > drift:
                        continue
                    for end, holes, rule in rules(A[i:y+e], B[j:y-e], bit, x == 0, y == n):
                        dest = y, e, end
                        value = cost[here]+holes
                        if value < cost.get(dest, 2*n+1):
                            cost[dest], prev[dest] = value, (here, rule)
    at, steps = last, []
    while at != first:
        at, rule = prev[at]
        steps.append((*at[:2], rule))
    return cost[last], steps[::-1]


def expand(a, b, steps):
    paths = [[(0, 0, q)] for q in (0, 1)]
    for x, offset, (u, v, plan) in steps:
        it = iter(plan)
        for q, (st, gs, h) in enumerate(((u, a, x+offset), (v, b, x-offset))):
            for i, j in sections(st):
                m = sum(gs[h+i:h+j])+j-i-1
                t = next(it)
                if t:
                    paths[q].extend((x+r, y, z) for r, y, z in
                                    gap(m, t[0], t[0], t[-1], (0, -1, 0)))
                r, y, z = st[j]
                paths[q].append((x+r, y, z))
    return paths


def sheet(word, w=None, drift=2):
    head, gs, tail = split(word)
    h = len(gs)+1
    assert head < len(word)
    w = max(2, isqrt(h//2)) if w is None else w
    assert w >= 2
    pads = (-h) % (4*w)
    if pads:
        gs.extend([tail]+[0]*(pads-1))
    path = [(0, 0, -i) for i in range(head, 0, -1)]
    total = 0
    for start in range(0, h, 4*w):
        z0 = start//(2*w)
        rows = [None]*4
        # Face 1 uses inversion through the center of this four-row box.
        for y in (0, 1):
            i, j = ((0, 3), (2, 1))[y]
            def row(r):
                t = start+w*r
                data = gs[t:t+w-1]
                return data[::-1] if (r+y) % 2 else data
            a, b = row(i), row(j)
            holes, steps = pair(a, b, drift)
            total += holes
            for r, seq in zip((i, j), expand(a, b, steps)):
                if (r+y) % 2:
                    seq.reverse()
                if y:
                    rows[r] = [(w-1-x, 1-u, z0+1-z) for x, u, z in seq]
                else:
                    rows[r] = [(x, u, z0+z) for x, u, z in seq]
        for r, seq in enumerate(rows):
            t = start+w*r
            if t:
                path.extend(bridge(path[-1], seq[0], gs[t-1]))
            path.extend(seq)
    if not pads:
        x, y, z = path[-1]
        path.extend((x, y, z+i) for i in range(1, tail+1))
    else:
        del path[len(word):]
    levels = (h+pads)//(2*w)
    edges = 9*w*levels-5*w-5*levels+2
    lower = edges-9*(pads+total)-h+1+sum(m > 0 for m in gs[:h-1])
    return path, total, lower


def new_class(word):
    return 'H' in word and 4*sheet(word)[2] >= 3*upper(word)


def covered(word):
    return new_class(word) or bend_sheet.covered(word)


def fast(word):
    if 'H' in word:
        path = sheet(word)[0]
        if passes(word, score(word, path), (3, 4)):
            return path
        return max((path, bend_sheet.fast(word)), key=lambda w: score(word, w))
    return bend_sheet.fast(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
