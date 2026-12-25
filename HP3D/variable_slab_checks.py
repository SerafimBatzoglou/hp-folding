"""Independent run prices, geometric masks and walk checks for VARIABLE_SLAB."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

from fold import score
from inner_slab_checks import adjacent
import inner_slab
import odd_slab
from scales import join
import slab_mix
import surface_shift
import two_sweeps
from two_sweeps_checks import directed, points
import uniform_checks
import variable_slab as alg
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Enable assertions')


def reference(key, m):
    k, L, P, S, V = key
    best = (0,)*6
    if m < 2:
        return best
    sizes = {2*(m//(2*k)), 2*((m+2*k-1)//(2*k))}
    sizes.update(u for u in (m//k, -(-m//k)) if u % 2)
    for n in sizes-{0, 1}:
        need = max(0, n*k-m)
        for q in {0, min(n, need)}:
            e = need-q
            if e > k-int(q > 0) or (e and n == 3):
                continue
            a = min(max(0, m-n*k), 2*((n-2)//2))
            kept = n*k-q-e+a
            c = int(m > kept)
            cuts = set(range(q))
            if 0 < q < n and not q % 2:
                cuts.remove(q-1)
                cuts.add(n-1)
            holes = [(i % 2, i//2, 0) for i in range(e)]
            lost = (9*q+12*e-sum(i+1 in cuts for i in cuts)
                    -sum(adjacent(x, y) for x, y in combinations(holes, 2)))
            faces = (0 in cuts)+(n-1 in cuts)-1
            geom = (F((12*k-3)*n, 2)-lost+faces+3*a+max(0, a-1)+c-(kept-1))
            val = geom
            for v, num, weight in ((L, q-F(a+c, 4), 1), (P, a+c, F(15, 16)),
                                   (S, sum(y == 0 for _, y, _ in holes), 1),
                                   (V, sum(y == 1 for _, y, _ in holes), F(3, 2))):
                val += weight*(F(2*v, 64)*num-F(v*v*n, 8192))
            best = max(best, (val*131072, n, q, e, a, c))
    assert int(best[0]) == best[0]
    return (int(best[0]), *best[1:])


def prices():
    assert (alg.STEP, alg.GROUP, alg.STRIP, alg.SCALE) == (4188750, 7260270, 112197, 131072)
    printed = Path(__file__).with_name('VARIABLE_SLAB.md').read_text().splitlines()
    weights = [tuple(map(int, s.strip('|').split('|'))) for s in printed
               if s.count('|') == 7 and s[1].isdigit()]
    assert len(weights) == 16 and {t[:-1]: t[-1] for t in weights} == alg.WEIGHTS
    assert sum(alg.WEIGHTS.values())+alg.STRIP == 10**6 and min(alg.WEIGHTS.values()) > 0
    v = [0]*3001
    rate = loss = F(0)
    count = 0
    for key, w in alg.WEIGHTS.items():
        k, L, P, S, V = key
        assert 3 <= k <= 20 and min(L, P, S, V) >= 0 and 4*L+3*P <= 256
        d = F(10*k-3, 2*k)-F(16*(L*L+S*S)+15*P*P+24*V*V, 131072*k)
        assert d > 0 and 2-F(L, 128)+F(15*P, 512) >= 0
        rate += d*w
        loss += d*w*(2*k-1)
        for m in range(1, len(v)):
            est = reference(key, m)
            assert est == alg.decision(key, m), (key, m, est, alg.decision(key, m))
            v[m] += w*est[0]
            count += int(est[1] % 2 == 1)
    assert v[1] == v[2] == 0
    lines = ((84, 143), (104, 151), (114, 159), (124, 166), (129, 173), (134, 189))
    assert alg.old.LINES[720] == lines
    def slack(m):
        extra = max([0]+[a*(m-1-b) for a, b in lines])
        due = 4188750*(m-1)-7260270
        return 200*(v[m]-131072*due)+131072*112197*extra
    low = min((slack(m), m) for m in range(3, len(v)))
    assert low == (827340000, 4)
    slope = rate+F(134*112197, 200)-4188750
    tail = slope*3001-loss-F(190*134*112197, 200)+4188750+7260270
    assert slope > 0 and tail > 0
    print('Run checks', (len(v)-1)*len(alg.WEIGHTS), 'odd maxima', count, 'minimum', low,
          'tail slope and margin', slope, tail, flush=True)


def classes():
    def margin(h, g, r, ell, y):
        q = (4188750*(h-g)-7260270*r+3071520*y
             +F(112197, 200)*(720*h-75*g-112*r))
        loss = F(3*(69*ell-81*r-12*g), 6445)
        return q/10**6-F(3, 16)*(20*h-2*g-3*(r+ell)-loss)
    v = margin(2000, 360, 86, 270, 43)
    assert v > F(2, 5)
    assert all(margin(*args) > 0 for args in ((0, -1, 0, 0, 0), (0, 0, -2, 0, -1),
                                              (0, 0, 0, 1, 0), (0, 0, 0, 0, 1)))
    print('Count margin per H', v/2000, flush=True)
    assert not alg.new_class('PPP')
    for size in range(8):
        for gs in product((0, 1, 2), repeat=size):
            word = 'PPH'+''.join('P'*i+'H' for i in gs)+'PPP'
            h, g, r, ell, y = slab_mix.counts(word)
            lengths = [len(x) for x in word.split('P') if x]
            kept = [m for m in lengths if m > 1]
            assert sum(m-1 for m in kept) == h-1-g and len(kept) <= r+1
            assert kept.count(2) >= y
            p = sum(4188750*(m-1)-7260270 for m in kept if m > 2)
            assert p >= 4188750*(h-1-g)-7260270*(r+1)+3071520*y
            if margin(h, g, r, ell, y) >= F(h, 10**6):
                assert alg.new_class(word)


def triples():
    printed = Path(__file__).with_name('VARIABLE_SLAB.md').read_text().splitlines()
    sizes = set()
    for line in printed:
        if not line.startswith('|') or line.count('|') != 3:
            continue
        _, size, body, _ = line.split('|')
        if len(size) != 3 or not size.isdecimal():
            continue
        d = tuple(map(int, size))
        sizes.add(d)
        path = [tuple(map(int, s)) for s in body.split()]
        assert len(path) == sum(d) and set(path) == {(i, j) for i in range(3) for j in range(d[i])}
        assert path[0] == (0, d[0]-1) and path[-1] == (2, d[2]-1)
        assert any(y == z == 0 for (_, y), (_, z) in zip(path, path[1:]))
        for (i, y), (j, z) in zip(path, path[1:]):
            assert abs(i-j) <= 1 and adjacent((-i, y, 0), (-j, z, 0))
    assert len(sizes) == 12
    count = 0
    for b in range(2, 21):
        for depths in ((b, b, b), (b, b+1, b+1), (b+1, b+1, b), (b, b+1, b), (b+1, b, b)):
            if b <= 3:
                assert depths in sizes and depths[::-1] in sizes
            for s, t in product((-1, 1), repeat=2):
                normal = alg.order(depths, sum(depths), (s, t))
                assert normal[0] == (0, depths[0]-1) and normal[-1] == (2, depths[-1]-1)
                assert len(normal) == len(set(normal))
                sites = {(i, j) for i in range(3) for j in range(depths[i])}
                assert set(normal) <= sites
                if s == t:
                    assert set(normal) == sites
                for side in (-1, 1):
                    foot = [(0, 0), (-s*side, 0), (-s*side, -t*side)]
                    walk = [(foot[i][0], j*side, foot[i][1]) for i, j in normal]
                    audit('H'*len(walk), walk)
                    count += 1
    print('Triple paths in cubic coordinates', count, flush=True)

def physical(word, key, w, start, dz, stats):
    k = key[0]
    runs = alg.plan(word, key)
    tiles = alg.skeleton(runs)
    split = alg.partition(tiles)
    mid, left, right = split
    placed = alg.realize(k, runs, tiles, split, w, start, dz)
    path = odd_slab.build(word, placed, mid, w, start, dz, order=alg.order)
    assert audit(word, path) == score(word, path)
    faces, holes, bias, N, target = alg.masks(k, runs, split)
    assert N == sum(len(t[2]) for t in placed)
    assert abs(left-(N-right)) <= 12
    assert len(bias) <= sum(c for *_, c in runs)
    # Evaluate the actual quadratic before taking the new linear bounds.
    Q = sum(r[3] for r in runs)
    A = sum(r[5] for r in runs)
    C = sum(r[6] for r in runs)
    flips = sum(a[-1] and b[3] > 0 and word[a[0]:b[0]].endswith('HP')
                and b[0]-a[0] == k*a[2]+a[5]+2 for a, b in zip(runs, runs[1:]))
    levels = Counter(i//2 for r in runs for i in range(r[4]))
    H = A+C
    def quad(f):
        X = A+f
        return ((Q+F(X, 4)-F(H, 2))**2+F(3*H*H, 4)+F(3*X*X, 16)
                +sum((F(3, 2) if j else 1)*u*u for j, u in levels.items()))
    assert target == 32*max(quad(0), quad(flips))
    _, L, P, S, V = key
    tangent = sum(b*(F(d*x, 32)-F(d*d*N, 8192)) for b, d, x in
                  ((1, L, Q-F(H, 4)), (F(15, 16), P, H), (1, S, levels[0]),
                   (F(3, 2), V, levels[1])))
    assert tangent <= 2*quad(flips)/N+F(C-flips, 2)
    rows = {}
    retained = set()
    for j, (side, length) in enumerate(((-1, left), (1, N-right))):
        pts = points(length, w, start, dz)
        for i, (x, z) in enumerate(pts):
            rows[left-1-i if side < 0 else right+i] = j, i, x, z
        assert directed(faces[j], side, pts) == two_sweeps.cross(faces[j], side, w, start, dz)
        expected = 0
        for lev, pair in enumerate(holes[j]):
            mask = [i for i, (_, z) in enumerate(pts) if i in pair[z % 2]]
            for a, b in combinations(mask, 2):
                x, z = pts[a]
                y, u = pts[b]
                if z == u or b-a == 1:
                    continue
                expected += adjacent((x, 0, z), (y, 0, u))
                if lev:
                    expected += adjacent((x, side, z), (y, 0, u))
                    expected += adjacent((x, 0, z), (y, side, u))
                    assert a in holes[j][lev-1][z % 2] and b in holes[j][lev-1][u % 2]
        assert expected == inner_slab.cross(holes[j], w, start, dz)
        stats['faces'] += 1
    for ix, (first, off, heights, count) in enumerate(placed):
        if ix in (mid, mid+1):
            continue
        last = off+len(heights)-1
        if rows[off][-1] != rows[last][-1]:
            stats['turn tiles'] += 1
            continue
        retained.update(path[first:first+count])
        assert word[first:first+count] == 'H'*count
        for col in range(off, last+1):
            j, i, x, z = rows[col]
            sign = 2*j-1
            def has(d):
                return (x, j+sign*d, z) in retained
            assert has(k-1) == (i not in faces[j][0])
            for lev, pair in enumerate(holes[j]):
                assert has(lev) == (i not in pair[z % 2]), (ix, col, lev)
            stats['columns'] += 1
    for index, (first, off, n, q, e, a, c) in enumerate(runs):
        stats['odd'] += n % 2
        stats['odd holes'] += n % 2 and e > 0
        end = off+n
        if off not in rows or end-1 not in rows or rows[off][0] != rows[end-1][0]:
            continue
        if rows[off][-1] != rows[end-1][-1]:
            continue
        j, _, _, z = rows[off]
        s = 2*j-1
        high = set()
        for t in range(off, end):
            _, i, x, _ = rows[t]
            if (x, j+s*k, z) in retained:
                high.add(i)
        inside = {rows[t][1] for t in range(off+1, end-1)}
        assert len(high) == a and high == faces[j][1+z % 2] & inside
        stats['rises'] += a
        if not c or end not in rows or rows[end][0] != j or rows[end][-1] != z:
            continue
        nxt = first+n*k+a
        x, y, z0 = path[nxt]
        assert word[nxt] == 'H' and (y, z0) == (j+s*k, z)
        idx = next(t for t in (end-1, end) if rows[t][2] == x)
        assert rows[idx][1] in faces[j][1+z % 2]
        if z % 2 and idx == end-1:
            back = (rows[end-2][2], j+s*(k-1), z)
            assert back in retained and adjacent(back, path[nxt]) and path[nxt-1] != back
        stats['extra H'] += 1
    stats['walks'] += 1


def layouts():
    stats = Counter()
    rng = Random(351)
    for key in alg.WEIGHTS:
        k = key[0]
        for test in range(16):
            lengths = ([rng.randrange(1, 6*k+5) for _ in range(16)]
                       +[3*k-2, 3*k-1, 3*k, 3*k+1, 5*k+1, 5*k+2, 5*k+3,
                         4*k, 5*k-1, 5*k-3, 5*k-5, 5*k-6])
            rng.shuffle(lengths)
            word = 'PPP'+''.join('H'*m+'P'*rng.choice([1, 1, 2, 11, 111]) for m in lengths)
            for dz in (-1, 1):
                w = rng.choice([1, 2, 4, 7, 12, 33, 150])
                physical(word, key, w, rng.randrange(2*w), dz, stats)
            if test < 4:
                for local in (False, True):
                    path = alg.slab(word, key, local=local)
                    assert audit(word, path) == score(word, path)
                    if local:
                        heights = [p[2] for p in path]
                        assert heights[0] == min(heights) and heights[-1] == max(heights)
                    stats['automatic'] += 1
        s = ('H'*(3*k+1)+'P'+'H'*(5*k-2)+'PPHHPP')*45
        ids = [i for i, c in enumerate(s) if c == 'H']
        path = join(s, ids, 512, lambda word: alg.slab(word, key, local=True))
        assert audit(s, path) == score(s, path)
        stats['joined'] += 1
    assert stats['odd holes'] and stats['extra H'] and stats['rises']
    print('Physical checks', dict(stats), flush=True)


HIST = {2: 43, 3: 12, 4: 7, 5: 10, 8: 3, 11: 2, 135: 1, 147: 1, 153: 1,
        155: 1, 165: 1, 172: 1, 177: 1, 188: 2}


def example(repeats):
    rng = Random(221)
    zeros = [m-1 for m, count in HIST.items() for _ in range(count)]*repeats
    groups = ([4]*70+[5]*16)*repeats
    gaps = [1]*(90*repeats)+[2]*(270*repeats)
    rng.shuffle(zeros)
    rng.shuffle(groups)
    rng.shuffle(gaps)
    i = zeros.index(187)
    zeros[i], zeros[0] = zeros[0], zeros[i]
    i = gaps.index(1)
    gaps[i], gaps[-1] = gaps[-1], gaps[i]
    out = ['PPH']
    j = 0
    for z, u in zip(zeros, groups, strict=True):
        out.append('H'*z+''.join('P'*x+'H' for x in gaps[j:j+u]))
        j += u
    return ''.join(out)[:-2]+'PPP'


def regression():
    word = example(1)
    assert slab_mix.counts(word) == (2000, 359, 86, 270, 43)
    assert alg.new_class(word) and not alg.old.new_class(word)
    old = [k for mix in slab_mix.WEIGHTS for k in mix]
    keys = old+[(k, 0, 0, L, P, S, V, 0) for k, L, P, S, V in alg.WEIGHTS]
    prev = max(sum(surface_shift.decision(key, m)[0]*c for m, c in HIST.items())
               for key in keys)
    assert F(prev, 65536) == F(234054985, 32768) < 7143
    assert alg.old.lower(alg.old.counts(word)) < 7143*200
    assert alg.best(word) == (945531172, (17, 4, 42, 1, 1))
    assert F(945531172, alg.SCALE) > 7213
    print('Best of 36 even choices, new price', F(prev, 65536), F(945531172, alg.SCALE),
          flush=True)
    for repeats in (1, 10, 50, 200):
        text = example(repeats)
        assert alg.new_class(text) and not alg.old.new_class(text)
        path = alg.solve(text) if repeats >= 50 else alg.slab(text, alg.best(text)[1])
        value = audit(text, path)
        bound = alg.upper(text)
        assert score(text, path) == value <= bound
        if repeats >= 50:
            assert 4*value >= 3*bound
        print('Walk', text.count('H'), value, bound, flush=True)


if __name__ == '__main__':
    if len(sys.argv) == 1:
        triples()
        prices()
        classes()
        layouts()
        uniform_checks.small(solver=alg)
        regression()
    else:
        raise SystemExit('Use python3 variable_slab_checks.py')
