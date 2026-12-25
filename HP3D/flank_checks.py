"""Independent cubic counts and forward certificates for FLANK.md."""

from itertools import product
from random import Random
from sys import argv

import flank_ratio
import pivot
from flank import ROWS, build, credits, flank, layer, plan, solve
from fold import split
from patterns import adj, crossing, edges
from pivot import turn
from relay import join, values
from switches import shapes
from terrace_checks import check
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Use assertions')

BAR = tuple(product(range(3), range(2), (0,)))
IDS = (0, 1, 2, 3, 6, 7, 26, 31)


def contacts(a, b):
    return sum(adj(x, y) for x in a for y in b)


def cubic(paths):
    extras = [[tuple(sorted(set(row)-set(BAR))) for row in rows] for rows in paths]
    widths = [1+max(x for x, y, z in row if not y) for row in paths[0]]
    for rows in paths:
        for w, row in zip(widths, rows):
            assert {x for x, y, z in row if not y} == set(range(w))
            assert max(y for x, y, z in row) == 0 and w in (3, 4)
    assert all(q[0] == () for q in extras)
    # Count the edges of two successive full levels, with and without
    # the new extras. Restore edges into a third, bare level.
    v = []
    for p in range(2):
        costs = []
        for i, u in enumerate(extras[1-p]):
            a = tuple((x, y, -1) for x, y, _ in BAR+u)
            entry = []
            for j, d in enumerate(extras[p]):
                if p and widths[j] > widths[i]:
                    entry.append(None)
                else:
                    new = edges(BAR+d)-edges(BAR)+contacts(a, d)+crossing(d, BAR)
                    entry.append(11+new-len(paths[p][j]))
            costs.append(entry)
        v.append(costs)
    return v, extras[0]


def geometry():
    paths = []
    for p in (0, 1):
        paths.append([])
        for j, row in enumerate(ROWS):
            pts, lanes = layer(j, p, 0)
            assert check(pts, lanes, 0) == 2*(j == 0)
            assert pts == [(x, y, 0) for x, y in row[::1-2*p]]
            assert pts[p*(len(pts)-1)] == (0, 0, 0)
            assert pts[(1-p)*(len(pts)-1)] == (row[-1][0], 0, 0)
            paths[p].append(tuple(pts))
    v, extra = cubic(paths)
    assert v == credits() and len(ROWS) == 17
    assert max(map(len, ROWS)) == 23 and v[1][14][14] == v[0][14][14] == 93
    assert edges(BAR) == 9 and crossing(BAR, BAR) == 13
    assert max(crossing(q, BAR) for q in extra) == 1
    assert max(crossing(BAR, q) for q in extra) == 3
    joins = 0
    for p, i, j in product(range(2), range(17), range(17)):
        if v[p][i][j] is None:
            continue
        a, b = layer(i, 1-p, 0)
        c, d = layer(j, p, 1)
        seam = join(a[-1], c[0], (2*p-1, 0, 0))
        check(a+c, b+[seam]+d)
        joins += 1

    # Actual surviving cap contacts to the whole top layer.
    triples = 0
    loss = []
    for j, mid in enumerate(ROWS):
        worst = -10**6
        for x in (2, 3):
            a, b = (x, 0, 0), (2, 1, 0)
            cap, lanes = turn(a, b, len(mid), 1)
            assert check([a]+cap+[b], lanes) == len(mid)+1
            assert cap[0] == (2, 0, 1) and cap[-1] == (2, 1, 1)
            assert len(cap) == len(mid) and min(z for _, _, z in cap) == 1
            assert lanes[0][1:] == ((x+1, 0, 0), (3, 0, 1), (1, 0, 0))
            assert lanes[-1][1:] == ((3, 1, 1), (3, 1, 0), (1, 0, 0))
            assert all(a[2] >= 1 and b[2] >= 1 and u[2] >= 0 for _, a, b, u in lanes[1:-1])
            inside = edges(tuple(cap))
            for i, u in enumerate(extra):
                if ROWS[i][-1][0] != x or v[1][i][j] is None:
                    continue
                for k, d in enumerate(extra):
                    other = tuple((2-x, 1-y, z) for x, y, z in d)
                    restored = inside+contacts(cap, BAR+u+other)
                    removed = v[1][i][j]+len(mid)+crossing(extra[j], d)
                    removed += crossing(u, BAR)+crossing(BAR, d)
                    worst = max(worst, removed-restored)
                    triples += 1
        loss.append(worst)

    deletion = []
    for d in range(12):
        lost = [(x if z % 2 == 0 else 2-x, 1, z) for i in range(d) for z, x in [divmod(i, 3)]]
        base = set(product(range(3), range(2), range(5)))-set(lost)
        base.update((3, 0, z) for z in range(5))
        z = (d+2)//3
        rest = max(contacts(lost, [(2-x, 1-y, z) for x, y, _ in q]) for q in extra)
        deletion.append(edges(tuple(lost))+contacts(lost, base)+rest)
    print(joins, 'joins,', triples, 'turn triples, losses', loss, 'deletion', deletion)
    return v, max(loss), max(3*e-11*d for d, e in enumerate(deletion))


def pivot_table():
    paths = [[], []]
    for i in IDS:
        w, shape, menu = shapes()[i]
        path, lanes = menu[0]
        assert set(path) == shape and len(path) == len(shape) and all(q is None for q in lanes)
        for p in (0, 1):
            pts = [(w-1-x+y if p else x, -y, 0) for x, y in path]
            assert check(pts, lanes) == 0
            assert pts[0] == ((w-1)*p, 0, 0) and pts[-1] == ((w-1)*(1-p), 0, 0)
            paths[p].append(tuple(pts))
    v, _ = cubic(paths)
    for p in (0, 1):
        assert v[p] == [[values(p, True)[j][i] for j in IDS] for i in IDS]
    return v, [len(q) for q in paths[0]]


def capacity(v, sizes, n, step, inc, slope, scale):
    """Forward exact lengths from each initial phase, plus backward induction."""
    m = len(sizes)
    end = n+max(sizes)-1
    actions = [[[(sizes[j], j, 3*b-8*sizes[j]) for j, b in enumerate(row) if b is not None]
                for row in mat] for mat in v]
    tab = [[[0]*m for _ in range(2)]]
    for t in range(1, end+1):
        tab.append([[max([0]+[u+tab[t-k][1-p][j] for k, j, u in moves if k <= t])
                     for moves in actions[p]] for p in (0, 1)])
    lower = min(tab[t][p][i]-tab[t-step][p][i]
                for t in range(n, end+1) for p in range(2) for i in range(m))
    assert lower >= inc and scale*inc >= slope*step
    cost = max((slope*(t+1)-scale*tab[t][p][0], t+1, p)
               for t in range(end+1) for p in range(2))
    for p0 in range(2):
        reach = [{} for _ in tab]
        reach[0][p0, 0] = 0
        best = 0
        for t, states in enumerate(reach):
            for (p, i), paid in states.items():
                best = max(best, paid)
                for j, size in enumerate(sizes):
                    if size+t <= end and v[p][i][j] is not None:
                        q = reach[t+size]
                        score = paid+3*v[p][i][j]-8*size
                        q[1-p, j] = max(q.get((1-p, j), score), score)
            assert best == tab[t][p0][0]
    print(m, 'shapes, capacity through', end, 'increment', lower, 'charge, z, phase', cost)
    return cost[0]


def counts(gs):
    g = sum(x > 0 for x in gs)
    r = sum(x > 0 and not y for x, y in zip(gs, gs[1:]+[0]))
    return len(gs)+1, g, r


def forward(gs, v):
    # Last shape and next phase at exact consumed lengths. Filter the
    # word by examining each new row's internal gaps directly.
    h = len(gs)+1
    tab = [{} for t in range(h+1)]
    tab[0][0, 0] = 0
    opt = 0
    for t, front in enumerate(tab):
        for j, row in enumerate(ROWS):
            end = t+len(row)
            if end > h or (j and any(gs[t:end-1])):
                continue
            for (p, i), paid in front.items():
                b = v[p][i][j]
                if b is None:
                    continue
                new = paid+b
                opt = max(opt, 3*new-8*end)
                tab[end][1-p, j] = max(new, tab[end].get((1-p, j), 0))
    return opt


def local(gs, rng):
    # Test the proof that compares one global prefix with scores on parts.
    rows, _, d = pivot.plan(gs)
    t, i, b = 0, 0, 0
    for a, j in enumerate(rows):
        b += values(a % 2, True)[j][i]
        t += len(shapes()[j][1])
        i = j
    assert t == len(gs)+1+d
    start = target = 0
    while start < len(gs)+1:
        stop = min(start+rng.randrange(35, 132), len(gs)+1)
        h, g, r = counts(gs[start:stop-1])
        target += max(3*(726*h-109*g-122*r), 20*(99*h+11*g-176*r))-13200
        start = stop
    assert 200*(3*b-8*d+3*sum(x > 0 for x in gs)) >= target


def physical(v, full):
    rng = Random(47019)
    tests = [[0]*(h-1) for h in range(162, 210)]
    tests += [[3]*(h-1) for h in range(162, 174)]
    for n in range(80):
        gs = []
        while len(gs) < 185+4*n:
            gs.extend([0]*rng.choice([0, 1, 2, 8, 14, 21, 23, 35, 94, 118, 192, 302]))
            gs.extend(rng.choices([1, 2, 3, 4, 11, 12, 39], k=rng.randrange(1, 20)))
        tests.append(gs)
    tests.append(([0]*21+[1, 1, 9, 2, 1, 1, 2]*2)*8)
    seen, dummies, comparisons = set(), set(), 0
    for n, gs in enumerate(tests):
        s = 'P'*(n % 9)+'H'+''.join('P'*g+'H' for g in gs)+'P'*(n % 19)
        h, g, r = counts(gs)
        assert split(s)[1] == gs
        rows, d, gain = plan(gs)
        assert len(rows) % 4 == 3 and gain == forward(gs, v)
        dummies.add(d)
        points, specs = build(rows)
        assert len(points) == h+d and len(specs) == h+d-1
        assert 8*gain >= 33*(h+1-g)-1086*(r+1)
        walk = flank(s)
        score = audit(s, walk)
        assert 3*score >= 8*h+3*g+gain-350
        assert 24*score >= 97*h-9*g-1086*r-3853
        if n % 10 == 0 or n >= 138:
            local(gs, rng)
            comparisons += 1
        if full and n in (0, 48, 62, 140):
            assert audit(s, solve(s)) >= score
        seen.update(rows)
    assert dummies == set(range(12))
    print(len(tests), 'walks,', len(seen), 'shapes used, all dummy counts,',
          comparisons, 'partition comparisons')


def main():
    v, loss, deletion = geometry()
    assert (loss, deletion) == (81, 59)
    assert 3*(13+4+loss-1)+deletion == 350
    assert capacity(v, list(map(len, ROWS)), 170, 23, 95, 33, 8) == 1086
    t, sizes = pivot_table()
    assert capacity(t, sizes, 32, 6, 12, 19, 10) == 176
    flank_ratio.main()
    physical(v, '--full' in argv)


if __name__ == '__main__':
    main()
