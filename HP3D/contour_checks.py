"""Cubic geometry, run scores, finite bounds and dual checks for CONTOUR."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random
from re import finditer

import contour as c
import forced_ratio
import forced_replay
import scales
from patterns import adj, check_path, fcc
from walk_checks import DELTAS, audit

if not __debug__:
    raise RuntimeError('Use assertions')

AB = ((988904, 565088), (246015, 449680), (24024, 44044), (52360, 147070))
LIMITS = (
    (6, 6, 1, 3900), (7, 7, 1, 6000), (8, 8, 1, 10500),
    (9, 9, 1, 24200), (10, 10, 1, 110300),
    (12, 1, 3, 5500), (13, 1, 3, 7200), (14, 1, 3, 9800),
    (15, 1, 3, 14500), (16, 1, 3, 24300),
    (17, 1, 4, 46700), (18, 1, 4, 129300), (19, 1, 4, 1466500),
    (12, 2, 3, 10000), (14, 2, 3, 24100), (16, 2, 3, 156300),
    (12, 3, 1, 20800), (13, 3, 3, 46300), (14, 3, 2, 135500),
    (12, 4, 1, 31600), (12, 5, 1, 53000), (12, 6, 1, 105500),
    (11, 8, 1, 108100),
)


def edge_count(sites):
    cells = set(map(fcc, sites))
    return sum((x+a, y+b, z+d) in cells for x, y, z in cells
               for a, b, d in DELTAS if (a, b, d) > (0, 0, 0))


def geometry():
    stats = Counter()
    for k, side, sign in product(range(2, 9), (-1, 1), (-1, 1)):
        base = int(side > 0)
        surface = base+side*(k-1)
        start = fcc((0, surface, 0))
        assert sum(min(side*(y-surface), 0) == side*(y-surface) and
                   tuple(v-w for v, w in zip(fcc((x, y, z)), start)) in DELTAS
                   for x, y, z in product(range(-1, 2), range(1-k, k+1), range(-1, 2))) == 9
        for a, b in product([k-1, k], repeat=2):
            for e in range(1+(a if a == b and a >= 2 else 0)):
                path = c.patch(0, 0, sign, side, (0, a+b-e, a, b, e))
                check_path(path)
                assert len(path) == a+b-e
                assert path[0] == (0, base+side*(a-1), 0)
                assert path[-1] == (sign, base+side*(b-1), 0)
                shape = {(x, base+side*j, 0) for x, h in [(0, a), (sign, b)]
                         for j in range(h)}
                assert set(path) <= shape
                holes = shape-set(path)
                assert len(holes) == e and edge_count(holes) == max(0, 2*e-3)
                stats['tiles'] += 1
            for dx, dz in [(sign, 0), (0, sign)]:
                left, right = (0, base+side*(a-1), 0), (dx, base+side*(b-1), dz)
                for m in range(int(a != b), 11):
                    detour = c.route(left, right, m)
                    check_path([left]+detour+[right])
                    assert len(detour) == m
                    for x, y, z in detour:
                        assert ((x == z == 0 and side*(y-left[1]) > 0)
                                or (x == dx and z == dz and side*(y-right[1]) > 0))
                    stats['routes'] += 1
    print('Local checks', dict(stats), flush=True)


def run_scores():
    # Independently price all permitted numbers of retained H's.
    table = {}
    shortened = holes = 0
    for k in range(2, 9):
        for m in range(1, 1809):
            value, t, q, e = c.decision(k, m)
            full = m//(2*k)
            candidates = [0, (10*k-3)*full+int(full > 0)]
            if m > 2*k*full and m >= 2:
                extra = 2*k*(full+1)-m
                for used in (0, min(2*full+2, extra)):
                    depth = k-int(used != 0)
                    missing = extra-used
                    if missing > depth or (missing and depth == 1):
                        continue
                    deduction = ((8*used+1 if used else 0)
                                 + min(12*missing, 10*missing+3))
                    candidates.append((12*k-3)*(full+1)-deduction-m+1)
            assert value == max(candidates)
            table[k, m] = value
            if m >= 128:
                assert c.decision(k, m+2*k)[0]-value == 10*k-3
            if m > 2*k*k+2*k:
                continue
            tiles = list(c.tiles('H'*m, k))
            assert t == len(tiles)
            if not t:
                assert not value
                continue
            assert 2*k*t <= m+2*k-1
            assert tiles[0][0] == 0 and tiles[-1][1] <= m
            assert all(a[1] == b[0] and a[3] == b[2] for a, b in zip(tiles, tiles[1:]))
            assert all(y-x >= max(u, v) and y-x == u+v-lost for x, y, u, v, lost in tiles)
            cols = [h for tile in tiles for h in tile[2:4]]
            low = [j for j, h in enumerate(cols) if h == k-1]
            assert set(cols) <= {k-1, k} and len(low) == q
            assert not low or max(low)-min(low)+1 == q
            assert sum(tile[-1] for tile in tiles) == e
            shortened += bool(q)
            holes += bool(e)
    for weights, (A, B) in zip(c.WEIGHTS, AB):
        assert len(weights) == 7 and min(weights) >= 0
        assert sum(n*F(10*k-3, 2*k) for k, n in enumerate(weights, 2)) == A
        deficits = [A*(m-1)-sum(n*table[k, m] for k, n in enumerate(weights, 2))
                    for m in range(2, 1809)]
        assert max(deficits) == B and B > 0
    print('Run scores', len(table), 'shortened', shortened, 'inner holes', holes, flush=True)


def thresholds():
    for g, r, row, h in LIMITS:
        a, b = AB[row-1]
        weights = c.WEIGHTS[row-1]
        margin = (a*(100-g)-b*r)*F(1, 100)-F(3, 4)*sum(weights)*(
            5-F(g, 200)-F(3*r, 400))
        rhs = a+b-F(3, 2)*sum(weights)
        for k, n in enumerate(weights, 2):
            rad = 2*(100*h+(2*k-1)*(r*h+100))*10**6
            high = 1+isqrt(rad//(100*k))
            assert 100*k*high**2 >= rad
            rhs += n*((6*k-1)*(3+F(high, 1000))+36*k)
        assert margin*h > rhs > 0, (g, r, h)
    print('Finite thresholds', len(LIMITS), flush=True)


def physical():
    rng = Random(8400)
    stats = Counter()
    for k in range(2, 9):
        for trial in range(120):
            lengths = [rng.randrange(1, 7*k+1) for _ in range(rng.randrange(5, 58))]
            if trial < 18:
                lengths = [max(1, trial)]*rng.randrange(4, 51)
            word = 'P'*rng.randrange(5)+''.join(
                'H'*n+'P'*rng.choice([1, 1, 2, 3, 4, 23, 96]) for n in lengths)
            ts = list(c.tiles(word, k))
            value = sum(c.decision(k, n)[0] for n in lengths)
            for w in (1, rng.randrange(2, 10)):
                walk = c.pack(word, k, w)
                actual = audit(word, walk)
                stats['controlled widths'] += 1
                if len(ts) < 4:
                    assert value <= 36*k
                    continue
                n = (len(ts)-2)//2
                rows = (n+w-1)//w
                assert actual >= value-(6*k-1)*(2*w+rows)-36*k
                if trial % 4:
                    continue
                # Audit the regular slab before and after every deletion.
                occupied = set()
                for j, (_, _, path) in enumerate(c.pieces(ts, w)):
                    if j < n or j >= n+2:
                        occupied.update(path)
                full = {(x, y, z) for x, _, z in occupied for y in range(1-k, k+1)}
                assert len(full) == 4*k*n
                lost = full-occupied
                outer = {p for p in lost if p[1] in (1-k, k)}
                before, after = edge_count(full), edge_count(occupied)
                assert before >= 2*n*(12*k-3)-(6*k-1)*(2*w+rows)
                assert before-after <= 9*len(outer)+12*(len(lost)-len(outer))-edge_count(lost)
                stats['deletion audits'] += 1

            direct = c.slab(word, k)
            v = audit(word, direct)
            assert v == c.score(word, direct) and v >= c.estimate(word, k)
            local = c.slab(word, k, True)
            audit(word, local)
            assert min(x[2] for x in local) == local[0][2]
            assert max(x[2] for x in local) == local[-1][2]
            stats['direct and guarded'] += 2

    # The last site at depth one would climb into the crossing ladder.
    word = 'HHP'*6+'P'*7
    path = c.pack(word, 2, 1, 7)
    audit(word, path)
    assert (3, 1, 0) in path and (3, 2, 0) in path and path[-1][2] >= 1
    for k in range(2, 9):
        word = 'P'*13+('HHPHHHPPHPPHHHHHHHPPPHHP'+'H'*(2*k+1)+'P'*8)*102+'P'*3
        indices = [i for i, t in enumerate(word) if t == 'H']
        walk = scales.join(word, indices, 512, lambda s: c.slab(s, k, True))
        audit(word, walk)
        stats['joined'] += 1
    print('Walks', dict(stats), flush=True)


if __name__ == '__main__':
    geometry()
    run_scores()
    thresholds()
    physical()
    assert forced_ratio.check(contour=True) == forced_replay.check(contour=True)
