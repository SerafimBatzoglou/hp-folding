"""Local strip table, independent FCC replay, periodic diagnostic and walk audit."""

from fractions import Fraction as F
from itertools import product
from random import Random

import lookahead
import overhang as alg
from fold import score, split
from patterns import crossing, edges
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Enable assertions')


ROWS = (0, 1, 2, 3, 6, 7, 25, 26, 31, 36, 37, 56, 61, 64, 72, 75, 81,
        90, 91, 92, 96, 103, 104, 105, 106, 123, 124, 127, 128, 130, 132)
PH = (0, 1)


def table():
    info = {}
    pay = {}
    for j in ROWS:
        k, _, masks, _ = lookahead.catalogue()[j]
        assert 0 in masks
        def free(side):
            count = 0
            for n in range(1, k):
                if any(t << (side*(k-1-n)) not in masks for t in range(1 << n)):
                    break
                count = n
            return count
        info[j] = k, free(0), free(1) if k >= 11 else 0
        for p in PH:
            col = lookahead.credit(p, j)
            for i in ROWS:
                if col[i] != 255:
                    pay[p, i, j] = 3*col[i]-8*k
    assert max(k for k, _, _ in info.values()) <= 20
    assert max(t for _, _, t in info.values()) == 6
    assert max(v for (p, i, j), v in pay.items() if info[j][2]) == 50
    assert all(pay[p, i, 0] == 0 for p in PH for i in ROWS)
    for p, i, j in pay:
        if i == 0:
            assert all(pay[p, t, j] >= pay[p, i, j] for t in ROWS)

    r = {}
    for n in range(430):
        for p in PH:
            for i in ROWS:
                best = 0
                if n:
                    for j, (k, _, t) in info.items():
                        if k <= n+1+t and (p, i, j) in pay:
                            value = pay[p, i, j]+r[max(n-k, 0), 1-p, j]
                            best = max(best, value)
                r[n, p, i] = best
    extension = min(r[n+320, p, i]-r[n, p, i]
                    for n in range(90, 110) for p in PH for i in ROWS)
    assert extension >= 1168
    gains = {}
    for z in range(9, 430):
        start = [r[z-t, p, i] for i, (_, _, t) in info.items()
                 if t or not i for p in PH]
        for b, p in product((1, 2), PH):
            start.append(max(pay[p, 0, j]+r[z+b-k, 1-p, j]
                             for j, (k, l, _) in info.items()
                             if l >= b and k <= z+b and (p, 0, j) in pay))
        gains[z] = min(start)
        assert gains[z] >= alg.bonus(z)
    assert all(not alg.bonus(z) for z in range(9))
    print('States', len(r), 'extension', extension, 'gains',
          [(z, gains[z]) for z in (73, 91, 122, 242)], flush=True)
    return r, info, pay


def replay(r, info, pay):
    """Rebuild credits in cubic coordinates and propagate paths to longer intervals."""
    base = tuple(product(range(3), (0, 1), (0,)))
    extra = {}
    legal = {}
    for j in ROWS:
        k, l, t = info[j]
        for p in PH:
            path, _ = lookahead.layer(j, p, 0, [0]*(k-1))
            assert len(set(path)) == len(path) == k
            extra[p, j] = tuple(sorted(set(path)-set(base)))
        assert max(x for x, y, _ in path if y == 0)+1 == lookahead.catalogue()[j][1]
        # Independently try every word on each free flank, in natural order.
        for left, right in ((l, 0), (0, t)):
            for letters in product((0, 1), repeat=left+right):
                flags = letters[:left]+(0,)*(k-1-left-right)+letters[left:]
                assert int(''.join(map(str, flags[::-1])), 2) in lookahead.catalogue()[j][2]
    for p, j in product(PH, ROWS):
        new = extra[p, j]
        bound = 11-info[j][0]+edges(base+new)-edges(base)
        bound += crossing(base, new)+crossing(new, base)
        for i in ROWS:
            old = extra[1-p, i]
            if p and (3, 0, 0) in new and (3, 0, 0) not in old:
                continue
            legal[p, i, j] = 3*(bound+crossing(old, new))-8*info[j][0]
    assert legal == pay
    # Empty suffixes allow the last row to pass the boundary by up to t+1.
    scores = dict.fromkeys(r, 0)
    edges_by_row = {(p, j): [(i, legal[p, i, j]) for i in ROWS if (p, i, j) in legal]
                    for p in PH for j in ROWS}
    for n in range(430):
        for p, j in product(PH, ROWS):
            k, _, t = info[j]
            if n+k >= 430 and n:
                continue
            for m in ([n+k] if n else range(max(1, k-1-t), k+1)):
                for i, price in edges_by_row[p, j]:
                    scores[m, p, i] = max(scores[m, p, i], price+scores[n, 1-p, j])
    assert scores == r
    assert all(scores[n, p, i]+1168 <= scores[n+320, p, i]
               for n in range(90, 110) for i in ROWS for p in PH)
    assert all(scores[n-1, p, i] <= scores[n, p, i]
               for n in range(1, 430) for p in PH for i in ROWS)
    tests = 0
    for z in range(9, 430):
        need = max(a*z-c for a, c in alg.PRICES)
        for p in PH:
            for j, (_, _, t) in info.items():
                for d in range(1, t+1):
                    assert 20*scores[z-d, p, j] >= need
                    tests += 1
            for d in (0, 1, 2):
                assert any(20*(legal[p, 0, j]+scores[z+d-k, 1-p, j]) >= need
                           for j, (k, left, _) in info.items()
                           if (p, 0, j) in legal and k <= z+d and d <= left) or (
                               d == 0 and 20*scores[z, p, 0] >= need)
                tests += 1
    print('Independent replay', len(legal), 'legal transitions,', tests, 'entrances', flush=True)


EVEN = [30]+[27]*29
MIXED = [2]*15+[3]*4+[6]*5+[73, 91, 91, 122, 122, 242]


def cycle(lengths):
    bodies = [[2]+[2]*k+[2 if not i else 1] for i, k in enumerate([7]*16+[6]*4)]
    bodies += [[1, 1]]+[[1]]*9
    return sum(([0]*z+body for z, body in zip(lengths, bodies, strict=True)), [])


def chain(gs):
    return 'H'+''.join('P'*k+'H' for k in gs)


def mixed_prices():
    from cross_checks import bonus, face, reward

    def components(m):
        trials = [face(k, m) for k in range(2, 9)]
        v = [3*(a+e*(k == 3)) for k, (a, e) in enumerate(trials, 2)]
        return [*v, 3*(reward(m)+bonus(m)), 8*(m-1)+alg.bonus(m-1)]

    values = [components(m) for m in range(2, 128+2*1680)]
    inc = [3*(10*k-3)*(840//k) for k in range(2, 9)]+[3*22*336, 233*84]
    for low, high in zip(values[126:126+1680], values[126+1680:], strict=True):
        assert [u-v for u, v in zip(high, low, strict=True)] == inc
    for weights, (a, b, c) in alg.MIXTURES:
        assert min(weights) >= 0 and sum(weights) == 1000 and 110*weights[-1] == c
        def total(v):
            return 10*sum(x*y for x, y in zip(weights, v, strict=True))
        penalty = max(a*z-total(v) for z, v in enumerate(values[:126+1680], 1))
        assert penalty == b and total(inc) >= 1680*a
        print('Mix', a, penalty, c, 'increment surplus', total(inc)-1680*a, flush=True)


def diagnostic():
    import cascade
    import contour
    from cross_checks import bonus, face, reward
    import forced_ratio as fr
    import internal_checks as old
    from linked_checks import sample
    import wide

    def collect(lengths):
        gaps = cycle(lengths)
        assert (len(gaps), gaps.count(1), gaps.count(2)) == (1000, 30, 157)
        y, _ = sample(gaps)
        counts = [[sum(row[1000:2000]) for row in bits]
                  for bits, _ in cascade.masks(gaps*3)]
        base = F(3*(20000-2*187-3*187), 16)
        assert 1000*y[16] == base+cascade.margin(counts, 1000, 187, 30, 157)
        return y

    y, other = collect(MIXED), collect(EVEN)
    assert y[:16]+y[17:] == other[:16]+other[17:]
    assert y[1:6] == [F(a, 1000) for a in (136, 208, 30, 21, 116)]
    assert y[16] == F(4432464869713, 1250000000000)
    assert sum(contour.decision(7, z+1)[0] for z in EVEN) == 4050
    tests = [[face(k, z+1) for z in MIXED] for k in range(2, 9)]
    tests.append([(reward(z+1), bonus(z+1)) for z in MIXED])
    slabs = [(sum(a for a, _ in pairs), sum(a+b for a, b in pairs)) for pairs in tests]
    assert max(max(row) for row in slabs) == 3551
    wide_values = [F(176*187+sum(a*z-27-wide.charge(a, c, z) for z in MIXED), 48)
                   for a, c, _ in wide.RATES]
    assert max(wide_values) == F(170311, 48)
    print('Mixed slab estimates', slabs, 'maximum WIDE', max(wide_values), flush=True)
    box = [(u, u) for u in y[1:6]]
    assert box == fr.tighten(box)
    table, _ = fr.program(box, contour=True)
    e, _, m, r, v, _, _, _, V, *_, q, diff = fr.BASIS
    table.append(2*r-v)
    for a, b, c in old.RATES:
        table.append(q-(a*e-(b-200)*(m-v)-c*r)/200)
    table.extend((r+v-diff-2*V/y[2], 2*v-diff-2*V/y[2]))
    table.extend(fr.linked_forms(table, box))
    a, b, scale = old.PRICE
    table.append(q-(a*(e-m+v)-b*r)/scale)
    table.extend(fr.linked_forms(table, box, internal=True))
    upper = 5000-F(187, 2)-F(3*187, 4)-F(57*157-69*30-12*187, 8500)
    assert len(table) == 582 and upper == F(4050849, 850)
    for assumed in [F(35411, 10), F(3551)]:
        y[15] = y[16] = assumed/1000
        assert all(lo <= a <= hi for a, (lo, hi) in zip(y[6:], fr.LIMITS, strict=True))
        assert all(sum(a*b for a, b in zip(y, row, strict=True)) >= 0 for row in table)
        old.check_scalar(y, box, table, 0)
        assert assumed < 3*upper/4 < F(10791, 3)
        print('Pointwise ratio', assumed/upper, 'bulk upper', upper, flush=True)


def walks():
    rng = Random(106021)
    cases = []
    for n in (1, 7):
        word = chain(cycle(MIXED)*n)
        assert alg.gross(word) == 10791*n+8
        assert alg.new_class(word) and alg.sufficient(word) == (n >= 7)
        cases.append(word)
    cases.extend((chain(cycle(EVEN)), 'H'*169, 'PP'+'H'*759+'P'*200))
    for i in range(24):
        lengths = [rng.choice((8, 9, 10, 20, 37, 44, 73, 91, 135)) for _ in range(5)]
        gs = [0]*rng.randrange(3)
        for z in lengths:
            gs.extend([0]*z)
            gs.extend(rng.choices((1, 2, 7, 23), k=1 if i % 2 else rng.randint(1, 8)))
        gs.extend([0]*max(20, 169-len(gs)))
        cases.append('P'*i+chain(gs)+'P'*(23-i))
    for i, word in enumerate(cases):
        _, gs, _ = split(word)
        _, excess = lookahead.plan(gs)
        bare = 8*(len(gs)+1)+3*sum(g != 0 for g in gs)
        assert bare+excess >= alg.gross(word)-50
        path = alg.solve(word) if i == 1 else alg.direct(word)
        s = audit(word, path)
        assert s == score(word, path) and s >= alg.lower(word)
        assert 3*s >= bare+excess-359
        if i == 1:
            assert 4*s >= 3*alg.octahedral.upper(word)
            print('Seven repeats', s, 'guaranteed', alg.lower(word),
                  'upper', alg.octahedral.upper(word), flush=True)
    print('Walks', len(cases), 'residues', sum(map(len, cases)), flush=True)


if __name__ == '__main__':
    replay(*table())
    mixed_prices()
    diagnostic()
    walks()
