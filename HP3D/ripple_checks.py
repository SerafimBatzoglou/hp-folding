"""Independent FCC edge audits, exact price checks and both rational replays."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
from re import finditer

from contour_checks import edge_count
from fold import score
import forced_ratio
import forced_replay
from linked_checks import RATES
import ripple as alg
from scales import join
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Use assertions')


def reference(k, m):
    best = (0,)*5
    # Use geometric edges, then subtract exactly the retained covalent edges.
    for t in {m//(2*k), -(-m//(2*k))} - {0}:
        base = (12*k-3)*t
        diff = 2*k*t-m
        if diff <= 0:
            raised = min(-diff, 2*t-2)
            extra = 2*raised+max(raised-1, 0)
            lost = 2*k*t+raised-1
            best = max(best, (16*(base+extra-lost-int(k in (2, 3)))-t, t, 0, 0, raised))
            continue
        for outer in {0, min(2*t, diff)}:
            inside = diff-outer
            h = k-(outer != 0)
            if inside and not (2 <= h and inside <= h):
                continue
            cost = 9*outer-min(outer, max(0, outer-1))+min(12*inside, 10*inside+3)
            both = int(outer == 2*t)
            rebate = (both+int(both or outer % 2)-1)*int(k in (2, 3))
            value = 16*(base-cost-m+1+rebate)+8*outer-t
            best = max(best, (value, t, outer, inside, 0))
    return best


def prices():
    weights = {7: 97, 6: 744, 4: 543, 3: 2420, 2: 6196}
    assert weights == alg.WEIGHTS and sum(weights.values()) == 10000
    assert alg.PRICE == (4360201, 1301582, 1000000)
    values = {}
    for m in range(1, 464):
        total = 0
        for k, mult in weights.items():
            a = reference(k, m)
            assert a == alg.decision(k, m), (k, m, a, alg.decision(k, m))
            total += a[0]*mult
        values[m] = total
    assert values[1] == 0
    delta = sum(w*(16*(10*k-3)-1)*(84//k) for k, w in weights.items())
    assert {values[m+168]-values[m] for m in range(128, 296)} == {delta}
    A, B, _ = alg.PRICE
    assert delta*100 > 16*A*168
    high = max((16*A*(m-1)-100*values[m], m) for m in range(2, 296))
    assert high[0] <= 16*B
    print('Prices', high, 'increment', delta, flush=True)


def cubic(i, w, offset):
    """Generate a snake by iteration in axial coordinates, then convert to cubic."""
    x, z, sign = 0, 0, 1
    for _ in range(i+offset):
        if 0 <= x+sign < w:
            x += sign
        else:
            sign *= -1
            z -= 1
    return x, z, x+z


def smoothing():
    stats = Counter()
    for w in range(1, 24):
        hist = Counter()
        for start in range(2*w):
            a = cubic(0, w, start)
            for d in range(1, 2*w+3):
                b = cubic(d, w, start)
                adj = a[1] != b[1] and sum((x-y)**2 for x, y in zip(a, b)) == 2
                hist[d] += adj
                assert alg.hits({0, d}, w, start) == int(adj and d > 1)
                stats['pairs'] += 1
        assert hist == Counter({j: 2 for j in range(1, 2*w)})
    for n in (1, 2, 3):
        for bits in product((0, 1), repeat=4*n):
            faces = [{i for i in range(2*n) if bits[2*n*s+i]} for s in (0, 1)]
            q = sum(bits)
            for W in (1, 2, 4, 7):
                least = 1 if W < 4 else 2
                w, start = alg.choose(n, faces, W, least)
                assert least <= w <= W and 0 <= start < 2*w
                got = 0
                for marks in faces:
                    points = [cubic(i, w, start) for i in sorted(marks)]
                    got += edge_count((x, 0, z) for x, z, _ in points)
                    got -= sum(i+1 in marks for i in marks)
                bound = (F(W*q*q, (W+1)*(2*n+2*W-1))-F(3*q, W+1)
                         - F(2*q*least*(least-1), W*(W+1)))
                assert got >= bound
                stats['patterns'] += 1
    print('Averaging', dict(stats), flush=True)


def ledger(word, k, w, start, stats, *, clear=False):
    runs = list(alg.plans(word, k))
    T = sum(t for _, _, t, *_ in runs)
    n = (T-2)//2
    c = T-2*n
    if n < 1:
        return
    path = alg.pack(word, k, runs, n, w, start, False, clear=clear)
    value = audit(word, path)
    assert value == score(word, path)
    pieces = list(alg.pieces(runs, k, n, w, start, clear=clear))
    assert len(pieces) == 2*n+2
    # Count just the H sites in regular tiles. The bridge and all rays are omitted.
    keep = {}
    for first, part in pieces[:n]+pieces[-n:]:
        for j, p in enumerate(part, first):
            assert word[j] == 'H' and path[j] == p
            keep[j] = p
    real = set(keep.values())
    assert len(real) == len(keep)
    base = {(x, j, z) for x, y, z in real for j in range(1-k, k+1)}
    assert len(base) == 4*n*k
    outer = {(x, y, z) for x, y, z in base-real if y in (1-k, k)}
    inside = base-real-outer
    raised = real-base
    left, right = alg.missing(runs, n)
    expected = set()
    for y, marks in [(1-k, left), (k, right)]:
        for i in marks:
            x, z, _ = cubic(i, w, start)
            expected.add((x, y, z))
    assert outer == expected
    rebates = sum(alg.hits(mark, w, start) for mark in (left, right))
    chain = sum(i+1 in mark for mark in (left, right) for i in mark)
    assert edge_count(outer) == chain+rebates
    Q = sum(q for _, _, _, q, _, _ in runs)
    E = sum(e for _, _, _, _, e, _ in runs)
    R = sum(r for _, _, _, _, _, r in runs)
    assert Q-2*c <= len(outer) <= Q and E-k*c <= len(inside) <= E
    assert R-2*c <= len(raised) <= R
    joins = sum(max(0, q-1) for _, _, _, q, _, _ in runs)
    exchange = sum(int(q == 2*t)+int(q % 2 or q == 2*t)-1 for _, _, t, q, _, _ in runs)
    assert chain >= joins+max(exchange-1, 0)-4*c
    holes = sum(max(0, 2*e-3) for _, _, _, _, e, _ in runs)
    assert edge_count(inside) >= holes-2*k*c
    turns = 2*(len({z for x, y, z in base})-1)
    full = edge_count(base)
    paid = edge_count(base & real)
    assert paid >= full-9*len(outer)-12*len(inside)+chain+rebates+edge_count(inside)
    raised_edges = edge_count(real)-paid
    expected_gain = sum(2*r+max(0, r-1) for _, _, _, _, _, r in runs)
    assert raised_edges >= expected_gain-3*turns-8*c-4
    cov = sum(j+1 in keep for j in keep)
    assert value >= paid+raised_edges-cov
    assert cov <= 2*k*T-Q-E+R-len(runs)
    stats.update(walks=1, outer=len(outer), inner=len(inside), raised=len(raised),
                 shared=rebates, diagonal=sum(r % 2 for *_, r in runs))


def geometry(depths=None):
    rng = Random(90117)
    stats = Counter()
    for k in alg.WEIGHTS if depths is None else depths:
        for w in range(1, 7):
            for offset in range(2*w):
                for mode in range(4):
                    size = [2*k-2, 2*k-1, 4*k+1, 6*k+3][mode]
                    word = 'PPP'+('H'*size+'P')*9+'H'*size+'PP'
                    ledger(word, k, w, offset, stats)
        for i in range(300):
            parts = []
            for _ in range(rng.randint(3, 16)):
                parts.append('H'*rng.randint(1, 10*k+1))
                parts.append('P'*rng.choice((1, 2, 3, 8, 39)))
            word = 'P'*(i % 4)+''.join(parts)
            w = rng.randint(1, 13)
            ledger(word, k, w, rng.randrange(2*w), stats)
            for local in (False, True):
                path = alg.slab(word, k, local)
                assert audit(word, path) == score(word, path)
                if local:
                    zs = [z for x, y, z in path]
                    assert zs[0] == min(zs) and zs[-1] == max(zs)
                stats['automatic'] += 1
        word = ('H'*(2*k-2)+'PH'+'H'*(4*k)+'PP')*80
        path = join(word, [i for i, x in enumerate(word) if x == 'H'], 128,
                    lambda s: alg.slab(s, k, True))
        assert audit(word, path) == score(word, path)
        stats['joins'] += 1
    for word in ('', 'P', 'PPP', 'H', 'HP', 'PPHH', 'HHPHH'):
        path = alg.solve(word)
        assert audit(word, path) == score(word, path)
    assert alg.new_class('HP'*19+'H'*106)
    assert not alg.new_class('HP'*20+'H'*105)
    print('Geometry', dict(stats), flush=True)


def dual():
    for module in (forced_ratio, forced_replay):
        value = module.check(strips=('ripple_dual.txt', 75000, RATES),
                             consistency=True, coupled=True, linked=True,
                             slabs=((alg.PRICE,), 330000, 50160))
        assert value == F(2599399858367, 512000000000000000)


if __name__ == '__main__':
    prices()
    smoothing()
    geometry()
    dual()
