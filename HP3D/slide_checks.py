"""Geometric audit, exhaustive offset tests and an independent ratio proof."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import lcm
from random import Random

import slide
import slide_ratio
from patterns import fcc
from walk_checks import audit, DELTAS

if not __debug__:
    raise RuntimeError('Run with assertions')


def reference(gs, reverse):
    # Pair consecutive vertices on each alternating path, without using
    # the folding algorithm's matching or indexing scheme.
    n = len(gs)
    d = {i for i, m in enumerate(gs) if m >= 2}
    u = {i for i, m in enumerate(gs) if m}
    a = 0
    while a < n:
        b = a+1
        while b < n and min(gs[b-1:b+1]) == 0 and max(gs[b-1:b+1]) >= 2:
            b += 1
        path = list(range(a, b))
        if reverse:
            path.reverse()
        for j in path[:2*(len(path)//2)]:
            d.discard(j)
            u.add(j)
        a = b
    return d, u


def paths():
    tests = 0
    for n in range(1, 10):
        for gs in product((0, 1, 2), repeat=n):
            counts = []
            g = sum(m > 0 for m in gs)
            r = sum(m and (i == 0 or not gs[i-1]) for i, m in enumerate(gs))
            for p, (bits, moves) in enumerate(slide.masks(gs)):
                d, u = reference(gs, p)
                assert d == set(i for i, b in enumerate(bits[0]) if b)
                assert u == set(i for i, b in enumerate(bits[1]) if b)
                assert len({i+s for i, s in enumerate(moves) if s}) == len(u)-g
                counts.append(len(d))
                q = 1-2*p
                assert all(not 0 <= i+q < n or gs[i+q] for i in d)
                assert len(d)+r <= g+1 and sum(bits[3]) >= len(u)-r
                assert sum(bits[5]) == len(d)-sum(bits[2])
                assert sum(bits[6]) >= len(d)-2*sum(bits[2])-(len(u)-g)-1
            assert counts[0] == counts[1]
            tests += 1
    print('Matching words', tests)


def neighbors(p):
    x, y, z = fcc(p)
    for a, b, c in DELTAS:
        yield x+a, y+b, z+c


def edges(points):
    sites = set(map(fcc, points))
    return sum(q in sites for p in points for q in neighbors(p))//2


def physical(gs, w, t, offsets, data, stats, full=True):
    """Compute the objective from actual stations and cubic adjacency."""
    N = len(offsets)//2
    pts = slide.stations(len(gs)+1, w, offsets)
    ref = [reference(gs, p) for p in (0, 1)]
    indices, anchors = {}, {}
    for i, (a, b) in enumerate(zip(pts, pts[1:])):
        if a[1:] == b[1:]:
            y, z = a[1:]
            X = (min if y else max)(a[0], b[0])
            indices[X, y, z] = i
            anchors[i] = (X, y, z)
    hits, forced, singles = set(), set(), set()
    value = 0
    for z, y, X in product(range(N), (0, 1), range(t+2, w-t-2)):
        j = z+1-2*y
        if not 0 <= j < N:
            continue
        i = indices[X, y, z]
        d = ref[z % 2][0]
        if i not in d or indices[X, y, j] not in ref[j % 2][1]:
            continue
        q = (-1)**z
        hits.add(i)
        value += 14+4*(gs[i+q] > 1)
        if i-q not in d:
            forced.add(i)
            if gs[i+q] == 1:
                singles.add(i)
    adjacent = sum(i+1 in hits and anchors[i][1:] == anchors[i+1][1:] for i in hits)
    value -= 9*adjacent
    by_site = {fcc(anchors[i]): i for i in forced}
    credits = Counter()
    for i in forced:
        X, y, z = anchors[i]
        for p in neighbors(anchors[i]):
            if p in by_site and (j := by_site[p]) > i:
                if anchors[j][1] != y:
                    credits['across'] += 1
                elif anchors[j][0] == X:
                    credits['vertical'] += 1
                    if i in singles and j in singles:
                        credits['moved'] += 1
    value -= 2*sum(credits.values())
    if not full:
        return value
    encoded = sum(c for c, variables in slide.terms(w, t, N)
                  if all(data[a//2 % 2][0][k][i+offsets[a]] for a, k, i in variables))
    assert value == encoded
    plan = slide.assign(gs, pts, data)
    slots, spare, pairs = plan
    assert set(slots) == set(anchors)
    failed = {i for i in slots if gs[i] >= 2 and i not in spare}
    assert hits <= failed
    assert all(pts[i+(anchors[i][2] % 2 == 0)] == anchors[i] for i in forced)
    assert all(i-(anchors[i][2] % 2) in pairs for i in forced)
    head = len(gs) % 11
    tail = 17-head
    word = 'P'*head+'H'+''.join('P'*n+'H' for n in gs)+'P'*tail
    walk = slide.build(head, gs, tail, pts, plan)
    result = audit(word, walk)
    old = edges(pts)-gs.count(0)
    assert 2*(old-result) <= value+18*len(failed-hits)
    stats.update(credits)
    stats.update(walks=1, adjacent=adjacent, hits=len(hits), other=len(failed-hits),
                 pairs=len(pairs), residues=len(walk))
    return value


def sample(rng, m, i):
    if i % 5 == 0:
        return [2+(j % 3) for j in range(m-1)]
    if i % 5 == 1:
        return [1+(j % 2)*(1+j % 13) for j in range(m-1)]
    if i % 5 == 2:
        return [rng.choice([0, 1, 1, 1, 2, 2, 3, 8]) for _ in range(m-1)]
    return [rng.choice([0]*6+[1, 2, 3, 4, 33, 58]) for _ in range(m-1)]


def walks():
    rng = Random(11709)
    stats = Counter()
    for i in range(32):
        t, N = (2, 4) if i < 24 else (3, 3)
        w = rng.randrange(2*t+6, 25)
        m = 2*N*w+rng.randrange(2*w)
        gs = sample(rng, m, i)
        data = slide.masks(gs)
        costs = {s: physical(gs, w, t, s, data, stats, False)
                 for s in product(range(t), repeat=2*N)}
        stats['exhaustive offsets'] += len(costs)
        chosen = slide.choose(data, w, t, N)
        assert costs[tuple(chosen)]*len(costs) <= sum(costs.values())
        for a, c in enumerate(chosen):
            totals = [sum(v for s, v in costs.items() if s[a] == b) for b in range(t)]
            assert totals.index(min(totals)) == c
            costs = {s: v for s, v in costs.items() if s[a] == c}
        physical(gs, w, t, chosen, data, stats)
    for i in range(420):
        t = rng.randrange(1, 11)
        w = rng.randrange(2*t+6, 43)
        N = rng.randrange(1, 10)
        gs = sample(rng, 2*w*N+(i % 3)*(w-1), i)
        data = slide.masks(gs)
        offsets = [rng.randrange(t) for _ in range(2*N)]
        physical(gs, w, t, offsets, data, stats)
        if i % 3 == 0:
            physical(gs, w, t, slide.choose(data, w, t, N), data, stats)
    print('Physical walks', dict(stats), flush=True)
    for m in (0, 1, 47, 48, 128, 260):
        gs = sample(rng, m, 3)
        word = 'P'*9+('H' if m else '')+''.join('P'*n+'H' for n in gs)+'P'*37
        path = slide.solve(word)
        assert audit(word, path) == slide.score(word, path)
    print('Whole solver smoke tests', 6, flush=True)


def eliminate(rows):
    """Test simultaneous strict negativity on the nonnegative orthant."""
    for _ in range(3):
        if any(min(r) >= 0 and r[0] > 0 for r in rows):
            return True
        neg = [r for r in rows if r[-1] < 0]
        keep = [r[:-1] for r in rows if r[-1] == 0]
        for p in rows:
            if p[-1] > 0:
                keep.append(p[:-1])
                for n in neg:
                    keep.append([p[-1]*j-n[-1]*i for i, j in zip(p[:-1], n[:-1])])
        rows = keep
    return any(r[0] > 0 for r in rows)


def independent(restart=False):
    # An interval proof with monotone bounds in x. Columns are 1, W, R, v.
    def visit(a, b, p, t):
        u = [5-5*a/4, -F(1, 2), -F(5, 4), -F(3, 4)]
        P = [F(363, 100)-109*b/200, -F(109, 200), -F(231, 200), 0]
        Y = [F(33, 10)+11*a/30, F(11, 30), -F(11, 2), 0]
        if restart:
            Y = [(10+a)/3, F(1, 3), -F(10, 3), 0]
        q = (7-5*p/2)*b+t*(15*p-7)*b*b/2
        j = [F(7, 2)+a-b*q-3*t*b*b/8, 1-q, 1-q-9*p*b/2, -q-3*(1+t*b)/2]
        choices = [[4-6*b, 0, -2, -1], [4-6*b, -F(35, 53), -F(71, 53), -F(36, 53)],
                   [7/(2+2*b), 1, 1, 0], [F(35, 12)+a/4, 1, 1, 0], j, j]
        table = []
        for i, candidate in enumerate(choices):
            cost = 7291 if restart else 7286
            r = [7650*d+2350*e-cost*f for d, e, f in zip(Y if i == 5 else P, candidate, u)]
            scale = lcm(*(x.denominator for x in r))
            table.append([int(x*scale) for x in r])
        if eliminate(table):
            return 1
        assert b-a > F(1, 10**6), (a, b, p, t)
        mid = (a+b)/2
        return visit(a, mid, p, t)+visit(mid, b, p, t)
    print('Independent interval counts', [visit(F(0), F(1, 3), F(i, 2), t)
                                           for i, t in ((0, 1), (1, 1), (1, 0), (2, 0))])


if __name__ == '__main__':
    paths()
    walks()
    slide_ratio.main()
    independent()
