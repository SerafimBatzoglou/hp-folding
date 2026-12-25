"""Integer prices, odd distances, both dual replays and physical FCC audit."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm
from random import Random

import diagonal_slab as alg
import forced_ratio
import forced_replay
from linked_checks import RATES
import ripple
from ripple_checks import cubic
from scales import join
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Run with assertions')


def check_price(k, p, ends, m):
    # Reconstruct trial prices from geometric edges, including the covalent deduction.
    choices = [(0,)*6]
    if m >= 2:
        for t in {m//(2*k), (m+2*k-1)//(2*k)}-{0}:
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
                    marks = set(range(q))
                elif ends and q:
                    marks = {2*t-1, *range(q-1)}
                else:
                    marks = set(range(1, q+1))
                assert len(marks) == q
                bonds = sum(i+1 in marks for i in marks)
                join_credit = int(0 in marks)+int(2*t-1 in marks)-1
                geometric = ((12*k-3)*t-9*q-12*e+bonds+max(0, 2*e-3)
                             + ends*join_credit+3*a+max(0, a-1)+c)
                b = 64*(geometric-length+1)+8*p*(2*q-a-2*c)-p*p*t
                choices.append((b, t, q, e, a, c))
    result = max(choices)
    assert result == alg.decision(k, p, ends, m), (k, p, ends, m, result)
    return result[0]


def prices():
    assert alg.PRICE == (4359049496, 1155536840, 10**9)
    assert sum(alg.WEIGHTS.values()) == 10**6
    A, B, _ = alg.PRICE
    period = lcm(*(2*k for k, p, e in alg.WEIGHTS))
    assert period == 48
    v = {m: sum(t*check_price(*key, m) for key, t in alg.WEIGHTS.items())
         for m in range(1, 240)}
    assert v[1] == 0
    peak = max((64*A*(m-1)-1000*v[m], m) for m in range(2, 192))
    assert peak == (73954357720, 6) and peak[0] < 64*B
    jumps = {v[m+period]-v[m] for m in range(144, 192)}
    assert jumps == {13391000054} and min(jumps)*1000 > 64*A*period
    print('Price checks', peak, jumps)
    for mod in (forced_ratio, forced_replay):
        val = mod.check(strips=('diagonal_slab_dual.txt', 75000, RATES),
                        consistency=True, coupled=True, linked=True,
                        slabs=((alg.PRICE,), 330000, 50523))
        assert val == F(1571446153105061, 170000000000000000000)


def adjacent(a, b):
    return sum((x-y)**2 for x, y in zip(a, b)) == 2


def geometry_sum(face, pts):
    missing = face[0]
    rise = {i for i, (_, z, _) in enumerate(pts) if i in face[1+z % 2]}
    result = 0
    for i, j in combinations(sorted(rise | missing), 2):
        if pts[i][1] == pts[j][1] or not adjacent(pts[i], pts[j]):
            continue
        if j-i > 1:
            result += int(i in missing and j in missing)+int(i in rise and j in rise)
        if pts[i][0] == pts[j][0]:
            result -= int(i in rise and j in missing)+int(i in missing and j in rise)
    return result


def means():
    rng = Random(128001)
    layouts = 0
    for _ in range(140):
        n, W = rng.randrange(3, 24), rng.randrange(2, 11)
        face = [{i for i in range(n) if rng.randrange(3) == 0} for _ in range(3)]
        q, a, b = face
        total = pred = 0
        for w in range(1, W+1):
            for start in range(2*w):
                pts = [cubic(i, w, start) for i in range(n)]
                got = geometry_sum(face, pts)
                assert got == alg.cross(face, w, start)
                total += got
                layouts += 1
        for i, j in combinations(range(n), 2):
            d = j-i
            plus = 2*(i in q and j in q)+(i in a and j in b)+(i in b and j in a)
            minus = sum((i in q and j in r)+(i in r and j in q) for r in (a, b))
            pred += max(0, W-d//2)*(plus*(d > 1)-minus*(d % 2))
        assert pred == total
    print('Exact means', layouts)


def physical(word, key, w, start, counts):
    k, p, ends = key
    runs, T, M, prediction = alg.plan(word, *key)
    n = (T-2)//2
    assert n >= 1
    parts = list(ripple.pieces(runs, k, n, w, start, ends=ends))
    walk = ripple.pack(word, k, runs, n, w, start, False, ends=ends)
    audit(word, walk)
    regular = {}
    for lo, block in parts[:n]+parts[-n:]:
        assert walk[lo:lo+len(block)] == block and word[lo:lo+len(block)] == 'H'*len(block)
        regular.update((site, lo+i) for i, site in enumerate(block))
    high = dict(regular)
    pts = [cubic(i, w, start) for i in range(2*n)]
    marks = alg.marks(word, k, runs, n, ends)
    value = a_count = c_count = q_count = joins = 0
    prev = None
    for z, (lo, off, t, q, e, a) in enumerate(runs):
        edge = lo+2*k*t-q-e+a
        c = int(edge < len(word) and word[edge] == 'H')
        m = word.find('P', lo)
        m = (len(word) if m < 0 else m)-lo
        value += check_price(*key, m)
        a_count += a
        c_count += c
        q_count += q
        both = 0 < q < 2*t and q % 2 == 0 and ends
        first = int(q % 2 or q == 2*t or both)
        if prev is not None:
            joins += prev*first-ends*(prev+first-1)
        prev = int(q == 2*t or both)
        counts['split'] += int(both)
        counts['odd'] += a % 2
        if not c or z+1 == len(runs):
            continue
        j = 2*(off+t)-1
        if j+1 < 2*n:
            side, i, nxt = -1, 2*n-1-j, 2*n-2-j
        elif j >= 2*(T-n):
            side, i, nxt = 1, j-2*(T-n), j+1-2*(T-n)
        else:
            continue
        x, y, height = walk[edge]
        assert y == (k+1 if side == 1 else -k)
        high[walk[edge]] = edge
        if pts[i][1] == pts[nxt][1]:
            shift = int(x == pts[nxt][0])
            assert x == pts[(i, nxt)[shift]][0] and height == pts[i][1]
            idx = (i, nxt)[shift]
            assert idx in marks[int(side > 0)][1+height % 2]
            counts['shift' if shift else 'fixed'] += 1
    assert M == 2*q_count-a_count-2*c_count
    assert prediction == value+64*joins+F((4*M-p*T)**2, T)
    for side, face in zip((-1, 1), marks):
        assert geometry_sum(face, pts) == alg.cross(face, w, start)
        q = face[0]
        sky = k+1 if side == 1 else -k
        actual = {i for i, (x, z, _) in enumerate(pts) if (x, sky, z) in high}
        expect = {i for i, (x, z, _) in enumerate(pts) if i in face[1+z % 2]}
        assert q == {i for i, (x, z, _) in enumerate(pts) if (x, sky-side, z) not in regular}
        # Each row turn can change one lone rise and one omitted H at most.
        assert len(expect ^ actual) <= 4*(2+2*n//w)
        if w >= 2*n and start == 0:
            assert expect == actual
        lookup = {(x, z): i for i, (x, z, _) in enumerate(pts)}
        for i in actual:
            x, z, _ = pts[i]
            v = x, sky, z
            near = lookup.get((x, z+side))
            if near is not None:
                u = x, sky-side, z+side
                if abs(near-i) == 1:
                    counts['turns'] += 1
                    counts['covalent_turns'] += int(u in regular and abs(regular[u]-high[v]) == 1)
                elif near in q:
                    assert u not in regular
                    counts['blocked'] += 1
                else:
                    assert abs(regular[u]-high[v]) > 1
                    counts['diagonal'] += 1
            for j in actual:
                if j-i > 1 and pts[i][1] != pts[j][1] and adjacent(pts[i], pts[j]):
                    X, Z, _ = pts[j]
                    assert abs(high[X, sky, Z]-high[v]) > 1
                    counts['pairs'] += 1
    counts['layouts'] += 1


def check_walks():
    rng = Random(128002)
    counts = Counter()
    for key in alg.WEIGHTS:
        k, p, ends = key
        for trial in range(36):
            opts = [2*k+1, 2*k-1, 4*k+1, 4*k+2, 4*k-2, k+1, 8*k+3, 2*k-2]
            sizes = [2*k+1, 2*k-1, 4*k+1, 4*k-2]+[rng.choice(opts) for i in range(12)]
            s = 'P'*(trial % 5)+'H'*sizes[0]+'P'+'H'*sizes[1]
            for m in sizes[2:]:
                s += rng.choice(['P', 'P', 'PP', 'PHP', 'P'*31, 'PHPPHP'])+'H'*m
            s += 'P'*(trial % 4)
            w = rng.randrange(1, 26)
            physical(s, key, w, rng.randrange(2*w), counts)
            if trial < 3:
                physical(s, key, len(s)+1, 0, counts)
            for local in (False, True):
                path = alg.slab(s, *key, local=local)
                audit(s, path)
                if local:
                    z = [p[2] for p in path]
                    assert z[0] == min(z) and z[-1] == max(z)
                counts['automatic'] += 1
        s = ('H'*(2*k+1)+'P'+'H'*(2*k-1)+'PHPPHP'+'H'*(4*k+1)+'PP')*54
        path = join(s, [i for i, c in enumerate(s) if c == 'H'], 256,
                    lambda w: alg.slab(w, *key, local=True))
        audit(s, path)
        counts['joined'] += 1
    print('Physical', dict(counts))
    assert all(counts[i] > 0 for i in ('split', 'odd', 'fixed', 'shift', 'diagonal', 'blocked',
                                      'pairs', 'covalent_turns'))
    assert alg.sparse('HP'*1531+'H'*8469)
    assert not alg.sparse('HP'*1532+'H'*8468)
    for s in ('', 'P', 'PHPHPP', 'HHHHH', 'H'*153, 'H'*750, 'HPPHH'*220):
        path = alg.fast(s)
        audit(s, path)
        if len(s) <= 153:
            assert audit(s, alg.solve(s)) == audit(s, path)


if __name__ == '__main__':
    prices()
    means()
    check_walks()
