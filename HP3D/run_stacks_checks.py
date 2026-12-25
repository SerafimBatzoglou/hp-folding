"""Cubic verification of RUN_STACKS including all joints and the unbounded tail."""

from functools import cache
from itertools import product
from random import Random
import sys

import crossing
from fold import score
import joint_prefix
import lookahead
from patterns import check_path, fcc
import retained
import run_stacks as alg
import uniform_checks
from walk_checks import audit, DELTAS
import widening

if not __debug__:
    raise RuntimeError('Enable assertions')


BAR = tuple(product(range(3), range(2), (0,)))


@cache
def neighbors(a):
    return tuple(frozenset((x+i, y+j, z+k) for i, j, k in DELTAS)
                 for x, y, z in map(fcc, a))


@cache
def cloud(b, dz):
    return frozenset(fcc((x, y, z+dz)) for x, y, z in b)


def hits(a, b, dz=1):
    sites = cloud(b, dz)
    return sum(len(q & sites) for q in neighbors(a))


def geometry():
    sets = []
    for p in (0, 1):
        row = []
        for j, (k, w, masks, phases) in enumerate(alg.catalogue()):
            flags = [(min(masks) >> t) & 1 for t in range(k-1)]
            path, lanes = alg.layer(j, p, 0, flags)
            assert len(path) == len(set(path)) == k == 1+len(lanes)
            assert all(-64 < x < 62 and y <= 0 and not z for x, y, z in path)
            assert {x for x, y, z in path if not y} == set(range(w))
            if j >= retained.N:
                check_path(path)
                assert k <= 48 and not any(lanes) and masks == {0}
                assert path[0] == (3*p, 0, 0) and path[-1] == (3-3*p, 0, 0)
            extra = tuple(sorted(set(path)-set(BAR)))
            assert frozenset(extra) == phases[p]
            assert hits(BAR, extra) <= 3 and hits(extra, BAR) <= 1
            row.append(extra)
        sets.append(row)
    total = 0
    for p in (0, 1):
        for j, b in enumerate(sets[p]):
            base = 8-len(b)+hits(BAR+b, BAR+b, 0)//2-9+hits(BAR, b)+hits(b, BAR)
            for growth in (False, True):
                values = alg.credit(p, j, growth)
                for i, a in enumerate(sets[1-p]):
                    if max(i, j) < retained.N:
                        continue
                    legal = not p or growth or (3, 0, 0) in a or (3, 0, 0) not in b
                    u = base+hits(a, b)
                    assert 0 <= u <= 240 and values[i] == (u if legal else 255)
                    total += 1
    print('Cubic geometric entries involving new rows', total, flush=True)
    jj = joint_prefix.EXTENDED
    added = sets[0][retained.N:]
    assert added == sets[1][retained.N:] and len(added) == 47
    mx = debt = count = 0
    for p in (0, 1):
        left = [sets[1-p][i] for i in jj]
        right = [sets[p][i] for i in jj]
        to = [min(hits(a, s) for s in added) for a in left]
        back = [min(hits(s, b) for s in added) for b in right]
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                old = hits(a, b)
                mx = max(mx, old)
                debt = max(debt, old-to[i]-back[j])
                count += 1
    assert (count, mx, debt) == (61250, 51, 0)
    print('Old transitions, maximum link, maximum uncovered', count, mx, debt, flush=True)
    return added


def ends():
    """Bound the lengths of the two flanking parts of a run of ones."""
    single = triple = compressed = 0
    for j in joint_prefix.EXTENDED:
        k, masks = retained.catalogue()[j]
        if not j:
            continue
        assert (1 << (k-1))-1 not in masks
        if j >= 113:
            m = max(masks).bit_count()
            assert m <= 7 and max(masks) in ((1 << m)-1, ((1 << m)-1) << (k-1-m))
            assert k-1-m >= 3
            compressed = max(compressed, k+4)
            continue
        for mask in masks:
            w = format(mask, '0%db' % (k-1))
            single = max(single, k-len(w.lstrip('1')), k-len(w.rstrip('1')))
    for p, (i, j, k), sites, routes in crossing.paths():
        w = ''.join('1' if a else '0' for a in routes)
        assert '0' in w and len(sites) == len(w)+1 <= 14
        triple = max(triple, len(w)-len(w.lstrip('1')), len(w)-len(w.rstrip('1')))
    assert single <= 11 and triple <= 11 and compressed <= 28
    print('One-skip and triple end bounds, ARCHES span', single, triple, compressed)


def prices(rows):
    # Extend at the front. Store two maxima, unrestricted and containing row 42.
    count = len(rows)
    sizes = [3+len(b) for b in rows]
    start = [8-len(b)+hits(BAR+b, BAR+b, 0)//2-9+hits(BAR, b)+hits(b, BAR)
             for b in rows]
    transition = [[hits(a, b) for b in rows] for a in rows]
    assert (sizes[42], start[42], transition[42][42]) == (48, 85, 120)
    best = [[0]*2 for _ in range(665)]
    for force in (0, 1):
        dp = [[{} for p in (0, 1)] for n in range(665)]
        if not force:
            ordinary = dp
        for n in range(1, 665):
            for i in range(count):
                rest = n-sizes[i]
                if rest < 0:
                    continue
                nxt = ordinary if i == 42 else dp
                if rest == 0 and nxt is ordinary:
                    dp[n][1][i] = start[i]
                for parity in (0, 1):
                    values = nxt[rest][1-parity]
                    if values:
                        dp[n][parity][i] = start[i]+max(v+transition[i][j]
                                                         for j, v in values.items())
            best[n][force] = max(dp[n][0].values(), default=0)
    for a, lines in alg.LINES.items():
        assert max(s for s, k in lines)*96 <= 200*410-a*96
        for z in range(665):
            goal = max(0, *(s*(z-k) for s, k in lines))
            if not goal:
                continue
            force = int(z >= 569)
            value = max(200*best[n][force]-a*(n+1) for n in range(1, z-28))
            assert value >= goal, (a, z, value, goal)
        print('Checked price', a, 'through 664 including 96 extendible residues', flush=True)


def examples():
    # Include a different cap size, directly adjacent tall rows and long bridges.
    rng = Random(338002)
    added = list(range(retained.N, alg.N))
    for j in added:
        for left in (0, 1):
            rows = rng.choices(added, k=19)
            rows[9] = j
            rows[2+left] = 0
            rows[13+left] = 0
            gaps = []
            for i, k in enumerate(rows):
                if i:
                    choices = [1, 2, 3, 101, 300] if i % 2 and rows[i-1] == 0 else [0, 1, 2, 133]
                    gaps.append(rng.choice(choices))
                gaps.extend([0]*(alg.catalogue()[k][0]-1))
            text = 'H'+''.join('P'*g+'H' for g in gaps)
            kept = [i for i, c in enumerate(text) if c == 'H']
            expected = sum(alg.credit(i % 2, k, True)[rows[i-1] if i else 0]
                           for i, k in enumerate(rows))+sum(g > 0 for g in gaps)
            walk = alg.path(kept, rows)
            assert audit(text, walk) >= expected-600
    print('94 explicit stack walks with all new caps', flush=True)


def physical():
    texts = ['H'*2200, ('HHPP'*16+'H'*300+'HP'*55)*6,
             ('H'*83+'HPP'*54+'HHPPHPHPPHPHHHPP'*4)*12,
             'P'*300+('H'*301+'PHPPHPPHPHH'*15+'HPPP'*57)*5+'P'*600]
    for text in texts:
        data = alg.counts(text)
        flags = ''.join('0' if b == a+1 else '1' for a, b in zip(
            [i for i, c in enumerate(text) if c == 'H'],
            [i for i, c in enumerate(text) if c == 'H'][1:]))
        assert data[4] == [len(t) for t in flags.split('1') if t]
        assert data[5] == [len(t) for t in flags.split('0') if t]
        mid = [i for i, c in enumerate(text) if c == 'H'][100:-100]
        result = alg.plan(mid)
        v, rows, kept = result
        assert 200*v >= alg.lower(alg.counts(text[mid[0]:mid[-1]+1]))-6270
        def use(positions):
            assert positions == mid
            return result
        walk = widening.guarded_strip(text, optimizer=use, builder=alg.path)
        score0 = audit(text, walk)
        assert score0 == score(text, walk) and score0 >= v-2000
        assert 200*(score0+alg.LOSS) >= alg.lower(data)
        print('Physical', data[0], v, score0, alg.upper(text),
              sum(j >= retained.N for j in rows), sum(j < 0 for j in rows), flush=True)


def sample(seed, case):
    """Dispatch stress examples. Counts approximate, and do not realize all LP statistics."""
    rng = Random(seed)
    zeros, ones, singles = (
        ([1]*22+[2]*12+[4]*3+[6]*3+[12, 366, 367], [1]*18+[2]*7+[8]*15+[9]*3, 41),
        ([1]*19+[2]*10+[4]*2+[32]*8+[74]*7, [1]*22+[2]*5+[7]*14+[8]*5, 40),
        ([1]*14+[7]*24+[10]*42, [1]*31+[2]*10+[8]*12+[9]*27, 127))[case]
    if seed:
        rng.shuffle(zeros)
        rng.shuffle(ones)
    gaps = [int(x)*2 for z, u in zip(zeros, ones, strict=True) for x in '0'*z+'1'*u]
    ends = [i for i, v in enumerate(gaps)
            if v and (not gaps[i-1] or not gaps[(i+1) % len(gaps)])]
    rng.shuffle(ends)
    for i in ends[:singles]:
        gaps[i] = 1
    return gaps


def pressure():
    from packet_shift_checks import encode
    text = encode(sample(21, 0)*6)
    data = alg.counts(text)
    assert data[:4] == (6001, 1074, 258, 828)
    assert sum(max(0, z-200) for z in data[4]) == 1998
    assert alg.new_class(text)
    value = audit(text, alg.direct(text))
    print('Six repeats', data[:4], value, alg.upper(text), flush=True)
    assert 4*value >= 3*alg.upper(text)


def diagnostics():
    from packet_shift_checks import encode
    for seed, case in product((21, 0, 147), range(3)):
        text = encode(sample(seed, case))
        v, rows, c = alg.old.old.prepare(text)
        extra = [alg.old.mean(alg.old.windows(rows, k)) for k in (1, 2, 4, 8)]
        assert list(sorted(extra)) == extra
        print(seed, case, alg.counts(text)[:4], v, sum(r.value for r in rows)-c,
              *[round(float(a), 4) for a in extra], flush=True)
        alg.old.gain.cache_clear()


if __name__ == '__main__':
    if sys.argv[1:] == ['--walks']:
        physical()
    elif sys.argv[1:] == ['--pressure']:
        pressure()
    elif sys.argv[1:] == ['--diagnostics']:
        diagnostics()
    else:
        assert not sys.argv[1:]
        ends()
        prices(geometry())
        examples()
        uniform_checks.small(solver=alg)
