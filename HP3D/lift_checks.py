
"""Independent slot geometry, physical walks and exact comparisons for LIFT."""
from collections import Counter
from itertools import product
from random import Random

import diagonal
import diagonal_checks
import diagonal_ratio
import lift
import slide
from fold import ladder, score
from patterns import adj, fcc
from ray_checks import check_ladder
from slide_checks import edges, neighbors, reference, sample
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Use assertions')


def directions():
    for y, s in product(range(2), (-1, 1)):
        u = 2*y-1
        a, b = (0, y, 0), (s, y, 0)
        c, d = (0, y+u, -u), (s, y+u, -u)
        path = {n: ladder(n, c, d, (0, u, 0)) for n in range(2, 6)}
        assert check_ladder(a, b, path) == [(c, (0, u, 0)), (d, (0, u, 0))]
        # Two successive levels of the new geometry. Each chain end of
        # the source is adjacent to its entrance and one to the spare.
        x = min(0, s) if y else max(0, s)
        start = x, y+u, u
        spare = x, y+u, 0
        left, right = (0, y, u), (s, y, u)
        assert adj(left, start) and adj(right, start)
        p, q = (spare, start) if adj(left, spare) else (start, spare)
        check_ladder(left, right, {n: ladder(n, p, q, (0, u, 0)) for n in range(2, 6)})
        assert len({c, d, start, spare}) == 4


def counts():
    total = changed = 0
    for n in range(1, 11):
        for gs in product(range(3), repeat=n):
            g, l = sum(bool(i) for i in gs), gs.count(2)
            r = sum(bool(i) and (j == 0 or not gs[j-1]) for j, i in enumerate(gs))
            data = lift.masks(gs)
            pairs, f, s, a = [], [], [], []
            for side in (0, 1):
                q = 1-2*side
                d, m = reference(gs, side)
                x = len(d)
                v = l-x
                free = {i for i in range(n) if i not in m and 0 <= i-q < n and i-q not in m}
                assert free == {i for i, flag in enumerate(data[side][0][lift.FREE]) if flag}
                assert len(free) >= n-1-len(m)-r
                first = {i for i in d if i-q not in d}
                # Add the possible terminal successor here for the limiting inequalities.
                single = {i for i in first if not 0 <= i+q < n or gs[i+q] == 1}
                pairs.append(sum(i+q in d for i in d))
                f.append(len(first))
                s.append(len(single))
                a.append(sum(0 <= i+q < n and gs[i+q] >= 2 and i+q not in d for i in d))
                assert s[-1] >= x-2*pairs[-1]-a[-1]
                assert 2*f[-1] <= n+1 and len(m) == g+v
            assert abs(pairs[0]-pairs[1]) <= v
            changed += pairs[0] != pairs[1]
            f2, s2 = 2*x-sum(pairs), 2*x-2*sum(pairs)-sum(a)
            assert 4*f[0]*f[1] >= f2*f2-v*v
            assert 4*s[0]*s[1] >= max(0, s2)**2-9*v*v
            assert 2*(s[0]*f[1]+s[1]*f[0]) >= f2*s2-2*v*v-v*sum(a)
            total += 1
    print('ternary lists', total, 'with different pair counts', changed, flush=True)


def evaluate(objective, w, t, off, data):
    value = 0
    for c, variables in objective(w, t, len(off)//2):
        assert len(variables) == len({a for a, _, _ in variables})
        assert len(variables) <= 5
        assert all(0 <= i and i+t <= len(data[a//2 % 2][0][k]) for a, k, i in variables)
        if all(data[a//2 % 2][0][k][i+off[a]] for a, k, i in variables):
            value += c
    return value


def physical(gs, w, t, off, data, ref, stats, full):
    """Identify every lift from the neighbors of consecutive H stations."""
    pts, base, special = lift.plan(gs, w, t, off, data)
    slots, spare, pairs = base
    level, end = {}, {}
    for i, (a, b) in enumerate(zip(pts, pts[1:])):
        if a[1:] != b[1:]:
            continue
        y, z = a[1:]
        u = 2*y-1
        x, = (x for x in (a[0], b[0])
              if adj(a, (x, y+u, z)) and adj(b, (x, y+u, z)))
        level[x, y, z] = i
        end[i] = x, y, z
    def first(i):
        z = end[i][2]
        d = ref[z % 2][0]
        return i in d and i-(-1)**z not in d

    if full:
        initial = diagonal_checks.physical(gs, w, t, off, data, ref, Counter())
    else:
        initial = evaluate(diagonal.terms, w, t, off, data)
    old = diagonal.plan(gs, w, t, off, data)
    old_spare, old_routes = old[1][1], old[2]
    outside = {i for i in slots if gs[i] >= 2 and i not in old_spare}
    gain = 0
    changes = {}
    used = set()
    for i, (x, y, z) in end.items():
        u = 2*y-1
        j = level.get((x, y, z-u))
        if j is None or not t+2 <= x <= w-t-3:
            continue
        outside.discard(i)
        if not 2 <= z <= len(off)//2-3 or not first(i) or not first(j):
            continue
        far = [(Y, y+u, z-2*u) for Y in (pts[j][0], pts[j+1][0])]
        # Both far entrances must exist and be empty under the matching
        # on their own physical row. No algorithm masks used here.
        if any(level[a, y, c] in ref[c % 2][1] for a, _, c in far):
            continue
        assert j not in changes and j not in old_routes and i not in old_routes
        changes[j] = i
        assert set(far).isdisjoint(used)
        used.update(far)
        assert old_spare[j][0] in far and i not in old_spare
        assert spare[i][0] == slots[j]
        assert special[j][0] == far[0] and special[j][-1] == far[1]
        assert len(special[j]) == gs[j]
        assert i-z % 2 in old[1][2] and i-z % 2 not in pairs
        q = (-1)**z
        single = gs[i+q] == 1
        stats['single partner' if single else 'long partner'] += 1
        stats['odd' if gs[j] % 2 else 'even'] += 1
        stats['face '+str(y)] += 1
        stats['direction '+str(q)] += 1
        if i+q in ref[z % 2][0]:
            stats['next D'] += 1
        # Recover all five candidate neighbors by cubic adjacency.
        up = across = charge = 0
        near = set(neighbors((x, y, z)))
        for a, b, c in product(range(x-1, x+2), (0, 1), range(z-1, z+2)):
            if fcc((a, b, c)) not in near:
                continue
            if b == y and c == z+u:
                up += 1
                if first(level[a, b, c]):
                    charge += 1+int(a == x and single)
            elif b != y:
                across += 1
                if first(level[a, b, c]) and level[a, b, c+u] in ref[(c+u) % 2][1]:
                    charge += 1
        assert (up, across) == (2, 3)
        assert charge <= 3+single
        gain += (14 if single else 9)-2*charge

    assert set(special) == set(old_routes) | changes.keys()
    actual = evaluate(lift.terms, w, t, off, data)
    assert actual == initial-gain
    head, tail = len(gs) % 11, 17
    word = 'P'*head+'H'+''.join('P'*n+'H' for n in gs)+'P'*tail
    walk = slide.build(head, gs, tail, pts, base, special)
    result = audit(word, walk)
    assert 2*(edges(pts)-gs.count(0)-result) <= actual+18*len(outside)
    stats.update(walks=1, lifts=len(changes), multiple=int(len(changes) > 1),
                 both=int(bool(changes) and bool(old_routes)))
    return actual


def crowded(stats):
    # Leave a free row behind two matching rows of demands.
    # Vary the spacing and the relative offset on the two faces.
    w, t, n = 36, 2, 15
    off = [0]*(2*n)
    pts = slide.stations(2*w*n, w, off)
    before = stats['lifts']
    peak = 0
    for pattern in range(12):
        gs = [1]*(len(pts)-1)
        for i, (a, b) in enumerate(zip(pts, pts[1:])):
            y, z = a[1:]
            if b[1:] != a[1:]:
                continue
            if (z+(pattern % 3)*y) % 3 == 0:
                gs[i] = 0
                continue
            x = min(a[0], b[0])
            if 1 <= x <= w-3 and (x+y*(pattern//3)) % (2+pattern//6) == 0:
                gs[i] = [2, 3, 64, 101][(x+y+z+pattern) % 4]
        ref = [reference(gs, p) for p in (0, 1)]
        base = stats['lifts']
        physical(gs, w, t, off, lift.masks(gs), ref, stats, True)
        peak = max(peak, stats['lifts']-base)
    print('crowded lifts', stats['lifts']-before, 'peak', peak, flush=True)
    assert peak >= 60


def geometry():
    directions()
    rng = Random(6363)
    stats = Counter()
    for i in range(256):
        t = rng.randint(1, 6)
        w = rng.randint(2*t+6, 39)
        n = rng.randint(5, 12)
        gs = sample(rng, 2*w*n+rng.randrange(2*w), i)
        if i % 4 < 2:
            gs = [rng.choice([0, 0, 0, 1, 1, 2, 3, 8, 17]) for _ in gs]
        data = lift.masks(gs)
        ref = [reference(gs, p) for p in (0, 1)]
        for off in ([rng.randrange(t) for _ in range(2*n)],
                    slide.choose(data, w, t, n, lift.terms, arity=5)):
            physical(gs, w, t, off, data, ref, stats, True)
    for i in range(3):
        w, t, n = 12, 2, 5
        gs = [rng.choice([0, 0, 0, 1, 2, 3, 8]) for _ in range(2*w*n-1)]
        data = lift.masks(gs)
        ref = [reference(gs, p) for p in (0, 1)]
        costs = {off: physical(gs, w, t, off, data, ref, stats, False)
                 for off in product(range(t), repeat=2*n)}
        chosen = tuple(slide.choose(data, w, t, n, lift.terms, arity=5))
        assert costs[chosen]*len(costs) <= sum(costs.values())
        for j, b in enumerate(chosen):
            sums = [sum(c for k, c in costs.items() if k[j] == v) for v in range(t)]
            assert b == sums.index(min(sums))
            costs = {k: c for k, c in costs.items() if k[j] == b}
    crowded(stats)
    assert all(stats[k] for k in ('single partner', 'long partner', 'both', 'multiple',
                                   'even', 'odd', 'face 0', 'face 1', 'next D',
                                   'direction 1', 'direction -1'))
    print('physical checks', dict(stats), flush=True)
    for h in (0, 47, 48, 169, 512):
        word = 'PP'+('H' if h else '')+''.join('P'*g+'H' for g in sample(rng, h, 4))+'PPP'
        path = lift.solve(word)
        assert score(word, path) == audit(word, path)
    print('whole solver checks', 5, flush=True)


if __name__ == '__main__':
    for job in (6, 7):
        assert diagonal_ratio.check(job) == diagonal_checks.second(job)
    counts()
    geometry()
