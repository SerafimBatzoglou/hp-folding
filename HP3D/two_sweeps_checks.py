"""Independent cubic checks of both sweeps, exact prices and dual replays."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from random import Random

import diagonal_slab as base
from fold import score
import forced_ratio
import forced_replay
import inner_slab as inner
from inner_slab_checks import adjacent
import isolated
from linked_checks import RATES
import raised
import ripple
from ripple_checks import cubic
import row_neighbors as rows
from scales import join
import two_sweeps as alg
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Use assertions')


def reference(key, m):
    k, b, L, P, S, V = key
    assert 4*L+15*P <= 256 and min(L, P, S, V) >= 0
    best = (0,)*6
    if m > 1:
        for t in {m//(2*k), -(-m//(2*k))}-{0}:
            need = max(0, 2*k*t-m)
            for q in {0, min(2*t, need)}:
                e = need-q
                depth = k-int(q > 0)
                if e > depth or (e and depth < 2):
                    continue
                a = min(2*t-2, max(0, m-2*k*t))
                length = 2*k*t-q-e+a
                c = int(m > length)
                cuts = set(range(q))
                if 0 < q < 2*t and q % 2 == 0:
                    cuts.remove(q-1)
                    cuts.add(2*t-1)
                holes = [(i % 2, i//2, 0) for i in range(e)]
                lost = (9*q+12*e-sum(i+1 in cuts for i in cuts)
                        -sum(adjacent(x, y) for x, y in combinations(holes, 2)))
                ends = (0 in cuts)+(2*t-1 in cuts)-1
                last = all((x, y, 0) in holes for x in (0, 1) for y in range(b))
                first = t == 1 and last
                rebate = max(0, 2*b-1)*(last+first-1)
                geom = ((12*k-3)*t-lost+ends+rebate+3*a+max(0, a-1)+c-(length-1))
                val = F(geom)
                for d, n, w in [(L, q-F(a+c, 4), 1), (P, a+c, F(15, 16)),
                                (S, sum(y == 0 for x, y, z in holes), 1),
                                (V, sum(y == 1 for x, y, z in holes), F(3, 2))]:
                    val += w*(F(2*d, 64)*n-F(d*d, 4096)*t)
                best = max(best, (val*65536, t, q, e, a, c))
    assert best == alg.decision(key, m), (key, m, best, alg.decision(key, m))
    return int(best[0])


def prices():
    assert sum(alg.WEIGHTS.values()) == 10**6 and alg.SCALE == 65536
    assert alg.PRICE == (4332516367, 646441111, 10**9)
    A, B, _ = alg.PRICE
    assert lcm(*(2*k[0] for k in alg.WEIGHTS)) == 240
    v = {m: sum(w*reference(key, m) for key, w in alg.WEIGHTS.items())
         for m in range(1, 624)}
    assert v[1] == 0
    least = min((1000*v[m]-65536*(A*(m-1)-B), m) for m in range(2, 384))
    jumps = {v[m+240]-v[m] for m in range(144, 384)}
    assert least == (34784, 2) and jumps == {68144590235283}
    assert min(jumps)*1000 > 65536*240*A
    print('Run prices', least, jumps)
    for mod in (forced_ratio, forced_replay):
        val = mod.check(strips=('two_sweeps_dual.txt', 75000, RATES),
                        consistency=True, coupled=True, linked=True,
                        slabs=((alg.PRICE,), 330000, F(123, 800)*330000))
        assert val == F(352548211200909601, 208896000000000000000000)


def points(n, w, start, dz):
    return [(x, -dz*z) for x, z, _ in (cubic(i, w, start) for i in range(n))]


def directed(face, side, pts):
    q, even, odd = face
    high = {i for i, (x, z) in enumerate(pts) if i in (odd if z % 2 else even)}
    total = 0
    for i, j in combinations(sorted(high | q), 2):
        x, z = pts[i]
        y, v = pts[j]
        if z == v:
            continue
        if j-i > 1 and adjacent((x, 0, z), (y, 0, v)):
            total += (i in q and j in q)+(i in high and j in high)
        if i in high and j in q:
            total -= adjacent((x, side, z), (y, 0, v))
        if i in q and j in high:
            total -= adjacent((x, 0, z), (y, side, v))
    return total


def means():
    rng = Random(13901)
    layouts = 0
    for _ in range(100):
        n, W = rng.randrange(3, 25), rng.randrange(2, 10)
        face = [{i for i in range(n) if rng.randrange(3) == 0} for _ in range(3)]
        q, a, b = face
        total = expected = 0
        for w in range(1, W+1):
            for start in range(2*w):
                for dz in (-1, 1):
                    pts = points(n, w, start, dz)
                    for side in (-1, 1):
                        value = directed(face, side, pts)
                        assert value == alg.cross(face, side, w, start, dz)
                        total += value
                        layouts += 1
        for i, j in combinations(range(n), 2):
            d = j-i
            both = 2*(i in q and j in q)+(i in a and j in b)+(i in b and j in a)
            mixed = sum((i in q and j in r)+(j in q and i in r) for r in (a, b))
            expected += max(0, W-d//2)*(4*both*(d > 1)-2*mixed*(d % 2))
        assert total == expected
    print('Directed geometry sums', layouts)


def physical(word, key, w, start, dz, counts):
    k = key[0]
    returns = len(key) == 2
    runs, T, M, _ = base.plan(word, *key, 0) if returns else alg.plan(word, key)
    n = (T-2)//2
    assert n > 0
    if returns:
        items = list(isolated.regular(raised.transitions(word, k, runs), T, n))
        log = []
        path = raised.pack(word, k, runs, n, w, start, items, log=log, dz=dz)
        faces, _ = rows.trial(word, k, runs, n, items)
        counts['doubles'] += len(log)
        assert alg.prediction(word, *key) >= inner.prediction(word, *key)
    else:
        path = ripple.pack(word, k, runs, n, w, start, False, ends=True, dz=dz)
        faces = base.marks(word, k, runs, n, True)
    assert audit(word, path) == score(word, path)
    pieces = list(ripple.pieces(runs, k, n, w, start, ends=not returns, clear=returns, dz=dz))
    retained = set()
    for lo, part in pieces[:n]+pieces[-n:]:
        assert word[lo:lo+len(part)] == 'H'*len(part) and path[lo:lo+len(part)] == part
        retained.update(part)
    owner = {s: i for i, s in enumerate(path) if word[i] == 'H'}
    pts = points(2*n, w, start, dz)
    lookup = {p: i for i, p in enumerate(pts)}
    holes = inner.hole_marks(runs, n)
    for side, face, levels in zip((-1, 1), faces, holes):
        assert directed(face, side, pts) == alg.cross(face, side, w, start, dz)
        edges = 0
        for j, pair in enumerate(levels):
            indices = [i for i, (x, z) in enumerate(pts) if i in pair[z % 2]]
            for i in indices:
                x, z = pts[i]
                if z == pts[i ^ 1][1]:
                    assert (x, int(side > 0)+side*j, z) not in retained
            for i, u in combinations(indices, 2):
                x, z = pts[i]
                y, v = pts[u]
                if u == i+1 or z == v or not adjacent((x, 0, z), (y, 0, v)):
                    continue
                edges += 1
                if j and x == y:
                    assert i in levels[j-1][z % 2] and u in levels[j-1][v % 2]
                    assert adjacent((x, side, z), (x, 0, v)) != adjacent((x, 0, z), (x, side, v))
                    edges += 1
        assert edges == inner.cross(levels, w, start, dz)
        counts['inner'] += edges
        sky = k+1 if side > 0 else -k
        cuts = face[0]
        for i, (x, z) in enumerate(pts):
            assert (i in cuts) == ((x, sky-side, z) not in retained)
            if i not in face[1+z % 2]:
                continue
            hi = (x, sky, z)
            if hi not in owner:
                assert min(x, w-1-x) < 5 or i < 4
                continue
            u = lookup.get((x, z+side))
            if u is None or abs(i-u) == 1:
                continue
            target = (x, sky-side, z+side)
            if u in cuts:
                assert target not in retained
                counts['block'] += 1
            else:
                assert adjacent(hi, target) and abs(owner[target]-owner[hi]) > 1
                counts['diagonal'] += 1
    counts['physical'] += 1


def walks():
    rng = Random(13902)
    counts = {-1: Counter(), 1: Counter()}
    for key in (*alg.WEIGHTS, *rows.PARAMS):
        k = key[0]
        for trial in range(10):
            sizes = [2*k+1, 2*k-1, k, k, k+1, k, 4*k-2, 4*k+1]
            sizes += [rng.randrange(k, 5*k+1) for _ in range(6)]
            s = 'P'*trial+'H'*sizes[0]+'P'+'H'*sizes[1]
            for m in sizes[2:]:
                s += rng.choice(['P', 'P', 'PP', 'PHP', 'P'*31, 'PHPPHP'])+'H'*m
            s += 'P'*(trial % 4)
            if not trial:
                s = ('H'*(6*k)+'PHPPHP')*10
            w = 18 if not trial else rng.randrange(1, 24)
            start = rng.randrange(2*w)
            for dz in (-1, 1):
                physical(s, key, w, start, dz, counts[dz])
            for local in (False, True) if len(key) > 2 else (False,):
                path = alg.slab(s, key, local=local)
                assert audit(s, path) == score(s, path)
                if local:
                    z = [p[2] for p in path]
                    assert z[0] == min(z) and z[-1] == max(z)
        if len(key) > 2:
            s = ('H'*(2*k+1)+'P'+'H'*(2*k-1)+'PHPPHP'+'H'*(4*k+1)+'PP')*54
            path = join(s, [i for i, c in enumerate(s) if c == 'H'], 256,
                        lambda v: alg.slab(v, key, local=True))
            assert audit(s, path) == score(s, path)
    print('FCC', counts)
    for count in counts.values():
        assert all(count[k] for k in ('inner', 'doubles', 'block', 'diagonal'))
    assert alg.sparse('HP'*123+'H'*677)
    assert not alg.sparse('HP'*124+'H'*676)


def example():
    gaps = ('2'*614+'0'*2219+'001'*216+'0'*2218+('1'+'0'*36)*2+'000001'*31+'01'*30
            +('0121'+'0'*25)*35+('0121011101'+'0'*32)*23+'1'*80
            +('10112122212111112112211'+'0'*14)*6)
    s = 'H'+2*''.join('P'*int(c)+'H' for c in gaps)
    target = rows.goal(s)
    assert s.count('H') == 16605 and target == 64*59985
    assert inner.best(s)[0]-target == -64*F(5891, 276)
    value, key = alg.best(s)
    assert value-target == 64*F(10715, 552) and alg.run_test(s)
    result = audit(s, alg.slab(s, key))
    assert result == 60658 and audit(s, alg.fast(s)) == result
    print('Example', key, result, target//64, inner.gap_bands.counts(s))


if __name__ == '__main__':
    prices()
    means()
    walks()
    example()
