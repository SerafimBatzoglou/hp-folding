"""Independent price construction, FCC geometry audits and two dual replays."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from random import Random

import diagonal_slab as base
from diagonal_slab_checks import geometry_sum
from fold import score
import forced_ratio
import forced_replay
import inner_slab as alg
import isolated
from linked_checks import RATES
import raised
import ripple
from ripple_checks import cubic
import row_neighbors as rows
from scales import join
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Use assertions')


def adjacent(a, b):
    x, y, z = (i-j for i, j in zip(a, b))
    return (x+y)**2+(y+z)**2+(x+z)**2 == 2


def price(key, m):
    k, ends, b, L, P, S, V = key
    assert 2*L+3*P <= 64 and min(L, P, S, V) >= 0
    best = (0,)*6
    for t in {m//(2*k), -(-m//(2*k))}-{0} if m > 1 else ():
        need = max(0, 2*k*t-m)
        for q in {0, min(2*t, need)}:
            e = need-q
            depth = k-int(q > 0)
            if e > depth or (e and depth < 2):
                continue
            a = min(2*t-2, max(0, m-2*k*t))
            length = 2*k*t-q-e+a
            c = int(m > length)
            if q == 2*t or q % 2:
                cuts = set(range(q))
            elif q and ends:
                cuts = {2*t-1, *range(q-1)}
            else:
                cuts = set(range(1, q+1))
            holes = [(i % 2, i//2, 0) for i in range(e)]
            lost = (9*q+12*e-sum(i+1 in cuts for i in cuts)
                    -sum(adjacent(x, y) for x, y in combinations(holes, 2)))
            credit = (ends*((0 in cuts)+(2*t-1 in cuts)-1)
                      +b*((len(holes) >= 2)*(1+(t == 1))-1))
            geom = ((12*k-3)*t-lost+credit+3*a+max(0, a-1)+c-(length-1))
            val = F(geom)
            for d, n, w in [(L, q-F(a+c, 2), 1), (P, a+c, F(3, 4)),
                            (S, sum(y == 0 for x, y, z in holes), 1),
                            (V, sum(y == 1 for x, y, z in holes), F(3, 2))]:
                val += w*(F(2*d, 64)*n-F(d*d, 4096)*t)
            best = max(best, (val*16384, t, q, e, a, c))
    assert best == alg.decision(key, m), (m, key, best, alg.decision(key, m))
    return int(best[0])


def prices():
    assert alg.SCALE == 16384 and sum(alg.WEIGHTS.values()) == 10**6
    assert alg.PRICE == (4345140905, 880980287, 10**9)
    A, B, _ = alg.PRICE
    assert lcm(*(2*k[0] for k in alg.WEIGHTS)) == 240
    values = {m: sum(w*price(key, m) for key, w in alg.WEIGHTS.items())
              for m in range(1, 624)}
    assert values[1] == 0
    least = min((1000*values[m]-16384*(A*(m-1)-B), m) for m in range(2, 384))
    jumps = {values[m+240]-values[m] for m in range(144, 384)}
    assert least == (4688, 2) and jumps == {17085789261365}
    assert min(jumps)*1000 > 16384*240*A
    print('Run prices', least, jumps)
    assert F(3071, 20000)*332000 <= 50979
    for mod in (forced_ratio, forced_replay):
        val = mod.check(strips=('inner_slab_dual.txt', 75000, RATES),
                        consistency=True, coupled=True, linked=True,
                        slabs=((alg.PRICE,), 332000, 50979))
        assert val == F(8191000941131981, 340000000000000000000)


def cross_audit(face, pts, side, w, start):
    expected = 0
    used = set()
    for j, marks in enumerate(face):
        positions = sorted(i for i, (_, z, _) in enumerate(pts) if i in marks[z % 2])
        for i, u in combinations(positions, 2):
            x, z, _ = pts[i]
            y, v, _ = pts[u]
            if z == v or u == i+1:
                continue
            a, b = (x, side*j, z), (y, side*j, v)
            if not adjacent(a, b):
                continue
            used.add((a, b))
            expected += 1
            if j and x == y:
                assert i in face[j-1][z % 2] and u in face[j-1][v % 2]
                al, bl = (x, side*(j-1), z), (y, side*(j-1), v)
                assert adjacent(al, b) != adjacent(a, bl)
                used.add((al, b) if adjacent(al, b) else (a, bl))
                expected += 1
    assert len(used) == expected == alg.cross(face, w, start)
    return expected


def means():
    rng = Random(13801)
    layouts = 0
    for _ in range(60):
        n, W = rng.randrange(2, 12), rng.randrange(2, 10)
        face = [(set(), set()) for j in range(4)]
        for i in range(n):
            size = rng.randrange(9)
            for u in range(size):
                for p in (0, 1):
                    face[u//2][p].add(2*i+(u+p) % 2)
        total = theory = 0
        for w in range(1, W+1):
            for start in range(2*w):
                pts = [cubic(i, w, start) for i in range(2*n)]
                total += cross_audit(face, pts, (-1)**start, w, start)
                layouts += 1
        for j, (even, odd) in enumerate(face):
            for i in even:
                for u in odd:
                    d = abs(i-u)
                    if d > 1:
                        theory += max(0, W-d//2)*(1+int(j > 0 and d % 2))
        assert total == theory
    print('Exact layout sums', layouts)


def physical(word, key, w, start, counts):
    k = key[0]
    returns = len(key) == 2
    ends = False if returns else key[1]
    if returns:
        runs, T, M, _ = base.plan(word, *key, 0)
    else:
        runs, T, M, _ = alg.plan(word, key)
    n = (T-2)//2
    assert n >= 1
    if returns:
        items = list(isolated.regular(raised.transitions(word, k, runs), T, n))
        path = raised.pack(word, k, runs, n, w, start, items)
        outer, _ = rows.trial(word, k, runs, n, items)
        assert alg.prediction(word, *key) >= rows.prediction(word, *key)
    else:
        path = ripple.pack(word, k, runs, n, w, start, False, ends=ends)
        outer = base.marks(word, k, runs, n, ends)
    assert audit(word, path) == score(word, path)
    pieces = list(ripple.pieces(runs, k, n, w, start, ends=ends, clear=returns))
    kept = {}
    for lo, part in pieces[:n]+pieces[-n:]:
        assert word[lo:lo+len(part)] == 'H'*len(part)
        assert path[lo:lo+len(part)] == part
        kept.update((site, i) for i, site in enumerate(part, lo))
    pts = [cubic(i, w, start) for i in range(2*n)]
    faces = alg.hole_marks(runs, n)
    for side, face, air in zip((-1, 1), faces, outer):
        counts['pairs'] += cross_audit(face, pts, side, w, start)
        assert geometry_sum(air, pts) == base.cross(air, w, start)
        for i, (x, z, _) in enumerate(pts):
            if z != pts[i ^ 1][1]:
                continue
            y0 = int(side > 0)
            for j in range(k-1):
                empty = (x, y0+side*j, z) not in kept
                assert empty == (j < len(face) and i in face[j][z % 2])
                counts['inner'] += empty
            assert ((x, y0+side*(k-1), z) not in kept) == (i in air[0])
    for r, s in zip(runs, runs[1:]):
        pos = s[1]
        if not (pos < n or pos > T-n):
            continue
        side = -1 if pos < n else 1
        i = 2*(n-pos)-1 if side < 0 else 2*(pos-T+n)-1
        if pts[i-1][1] != pts[i+2][1]:
            continue
        cols = []
        for u in (i, i+1):
            x, z, _ = pts[u]
            col = [(x, int(side > 0)+side*j, z) for j in range(k-1)]
            cols.append([site for site in col if site not in kept])
        actual = sum(adjacent(x, y) for x in cols[0] for y in cols[1])
        lower = alg.join(r[4], s[4] if s[2] == 1 else 0)
        assert actual >= lower
        counts['join'] += lower
    for pos, letter, flip, f, b in alg.leftovers(word, k, runs, ends):
        if not (pos < n or pos > T-n):
            continue
        i = 2*(n-pos)-1 if pos < n else 2*(pos-T+n)-1
        z = pts[i][1]
        if pts[i-1][1] != pts[i+2][1]:
            continue
        pivot = i+(pos < n)
        other = i+(pos > T-n)
        x = pts[other if flip and z % 2 else pivot][0]
        assert path[letter] == (x, -k if pos < n else k+1, z)
        actual = sum(abs(letter-u) > 1 and site[2] == z and adjacent(site, path[letter])
                     for site, u in kept.items())
        assert actual >= (b if z % 2 else f)
        counts['switch' if flip and z % 2 else 'stay'] += 1
    counts['physical'] += 1


def walks():
    rng = Random(13802)
    counts = Counter()
    for key in (*alg.WEIGHTS, *rows.PARAMS):
        k = key[0]
        for trial in range(10):
            sizes = [2*k+1, 2*k-1, k, k, k+1, k, 4*k-2, 4*k+1]
            sizes += [rng.randrange(k, 5*k+1) for _ in range(6)]
            s = 'P'*trial+'H'*sizes[0]+'P'+'H'*sizes[1]
            for m in sizes[2:]:
                s += rng.choice(['P', 'P', 'PP', 'PHP', 'P'*31, 'PHPPHP'])+'H'*m
            s += 'P'*(trial % 4)
            w = rng.randrange(2, 24)
            physical(s, key, w, rng.randrange(2*w), counts)
            if trial < 2:
                physical(s, key, len(s)+1, trial*(len(s)+1), counts)
            for local in (False, True) if len(key) > 2 else (False,):
                path = alg.slab(s, key, local=local)
                assert audit(s, path) == score(s, path)
                if local:
                    z = [p[2] for p in path]
                    assert z[0] == min(z) and z[-1] == max(z)
                counts['auto'] += 1
        if len(key) > 2:
            s = ('H'*(2*k+1)+'P'+'H'*(2*k-1)+'PHPPHP'+'H'*(4*k+1)+'PP')*54
            walk = join(s, [i for i, c in enumerate(s) if c == 'H'], 256,
                        lambda v: alg.slab(v, key, local=True))
            assert audit(s, walk) == score(s, walk)
            counts['joined'] += 1
    print('FCC', dict(counts))
    assert all(counts[v] for v in ('pairs', 'inner', 'join', 'switch', 'stay'))
    assert alg.sparse('HP'*3071+'H'*16929)
    assert not alg.sparse('HP'*3072+'H'*16928)
    for s in ('', 'P', 'PHPHPP', 'HHHHH', 'H'*153, 'H'*750, 'HPPHH'*220):
        path = alg.fast(s)
        audit(s, path)
        if len(s) <= 153:
            assert audit(s, alg.solve(s)) == audit(s, path)


def example():
    gaps = ('2'*772+'0'*2638+'001'*259+'0'*2638+('1'+'0'*36)*8+'000001'*34+'01'*36
            +('0121'+'0'*25)*42+('0121011101'+'0'*32)*25+'1'*119
            +('10112122212111112112211'+'0'*14)*6+'112'*3)
    s = 'H'+''.join('P'*int(c)+'H' for c in gaps)
    assert alg.gap_bands.counts(s) == (10016, 1670, 468, 890, 6, 67)
    target = rows.goal(s)
    best, key = alg.best(s)
    assert rows.best(s)[0]-target == -64*F(186009, 3896)
    assert best-target == 64*F(227507, 5304) and alg.run_test(s)
    result = audit(s, alg.slab(s, key))
    assert result == 36218 and 64*result >= target
    print('Example', key, result, F(target, 64))


if __name__ == '__main__':
    prices()
    means()
    walks()
    example()
