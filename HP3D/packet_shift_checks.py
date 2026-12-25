"""Recount the strip in cubic space, enumerate its dictionary and audit the walks."""

from collections import Counter
from itertools import combinations
from random import Random
import sys

from fold import score
import lookahead
from odd_slab_checks import lift, adjacent
import packet_shift as alg
import uniform_checks
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Run with assertions')


def footprint(z):
    out = []
    for face in (0, 1):
        i = (4-z if face else z) % 14
        j = alg.PACKET[i]
        k, width, masks, _ = lookahead.catalogue()[j]
        sites, _ = lookahead.layer(j, i % 2, 0, [0]*(k-1))
        assert len(set(sites)) == k and 0 in masks
        assert sorted(x for x, y, _ in sites if y == 0) == list(range(width))
        out.extend([(2-x, 1-y) if face else (x, y) for x, y, _ in sites])
    assert len(set(out)) == len(out)
    return out


def geometry():
    data = []
    for z in range(14):
        here, prev = footprint(z), footprint(z-1)
        cur = [lift(x, y, 0) for x, y in here]
        def inter(t, u=0):
            return sum(adjacent(lift(x+t, y+u, -1), p) for x, y in prev for p in cur)
        k = len(here)
        e = sum(adjacent(a, b) for a, b in combinations(cur, 2))
        x = inter(0)
        y = inter(alg.displacement(z)-alg.displacement(z-1))
        assert y == max(inter(t) for t in range(-3, 4))
        if z in (0, 5, 7, 12):
            assert inter(0, 1)-y == (1 if z in (0, 5) else 3)
        data.append((k, e, x, y))
    totals = list(map(sum, zip(*data)))
    assert totals == [180, 360, 378, 388]
    print('Periodic site and edge counts', totals, flush=True)
    return data


def dictionary():
    dist = Counter({(0, '1'): 1})
    for j in alg.PACKET:
        k, _, masks, _ = lookahead.catalogue()[j]
        nxt = Counter()
        for m in masks:
            for bit in ('0', '1'):
                text = format(m, '0%db' % (k-1))[::-1]+bit
                for (cost, prev), count in dist.items():
                    value = cost+22*text.count('1')+9*(prev+text).count('01')
                    nxt[value, bit] += count
        dist = nxt
    total = sum(dist.values())
    good = sum(n for (value, _), n in dist.items() if value >= 857)
    assert (total, good) == (786709151018385408000, 301335089962508616053)
    print('All words and qualified words', total, good, flush=True)


def encode(gaps):
    return 'H'+''.join('P'*x+'H' for x in gaps)


def parity():
    # Both faces and all length parities, independently of accepted masks.
    # For these all-zero interiors only the four distinguished bridges vary.
    for a in range(7):
        for b in range(7):
            gaps = [0]*90
            gaps[44] = gaps[22] = a
            gaps[68] = gaps[89] = b
            word = encode((gaps*4)[:292])
            p = alg.assemble(word, 0, 4)
            raw = audit(word, p)
            assert raw == 1188-292+sum(x > 0 for x in (gaps*4)[:292])
            cuts = []
            if a % 2 and b % 2 == 0:
                cuts += [7, 12]
            if a % 2 == b % 2 == 0:
                cuts += [5, 14]
            q = [(x, y-sum(z >= c for c in cuts), z) for x, y, z in p]
            val = audit(word, q)
            assert val == raw+sum(3 if z in (7, 12) else 1 for z in cuts)
            assert audit(word, alg.rigid_layers.optimize(word, p)) >= val
    print('Parity pairs', 49, flush=True)


def example():
    word = encode(list(map(int, alg.EXAMPLE*512)))
    a, b = (audit(word, alg.direct(word, optimize=x)) for x in (False, True))
    assert (a, b, alg.upper(word)) == (82679, 83446, 108929)
    assert alg.passes(word, b, (3, 4))
    print('Example', word.count('H'), a, b, alg.upper(word), flush=True)


def physical():
    rng = Random(214)
    def packet():
        while True:
            bits = ''
            for j in alg.PACKET:
                k, _, masks, _ = lookahead.catalogue()[j]
                interior = rng.choice(sorted(masks))
                bits += format(interior, '0%db' % (k-1))[::-1]+rng.choice('01')
            if alg.accepts(bits):
                return bits
    sizes = [lookahead.catalogue()[j][0] for j in alg.PACKET]
    assert sizes == [4, 3, 3, 4, 9, 11, 11, 4, 3, 3, 4, 10, 11, 10]
    assert alg.accepts(alg.EXAMPLE*2)
    assert sum(sizes) == 90 and sum(sizes[:5]) == 23
    tests = 0
    for i in range(72):
        n = 2+i % 7
        text = ''.join(packet() for _ in range(n)) if i >= 9 else alg.EXAMPLE*2*n
        options = (1, 2, 3, 4, 7, 137, 138) if i >= 60 else (1, 2, 3, 5)
        gaps = [int(x)*rng.choice(options) for x in text]
        prefix = [rng.randrange(8) for _ in range(rng.randrange(90))]
        suffix = [rng.randrange(6) for _ in range(rng.randrange(90))]
        word = 'P'*13+encode(prefix+gaps+suffix)+'P'*21
        assert alg.match(word)
        walk = alg.assemble(word, len(prefix), n)
        val = audit(word, walk)
        assert val == score(word, walk)
        t = (n-2)//2
        g = sum(x > 0 for x in gaps[:180*t+112])
        assert val >= 748*t+440-180*t-112+g
        if i % 4 == 0:
            rev = bool(i % 8)
            p = alg.direct(word[::-1] if rev else word, (rev, len(prefix), n))
            new = audit(word, p[::-1] if rev else p)
            assert new >= val
            # The first 14t internal cuts pair the occurrences at rows
            # 7 and 12 or 0 and 5 in opposite parts of the list.
            assert new >= 748*t+440-180*t-112+g+alg.bonus(gaps, 0, n)-12
        tests += 1
    print('Arbitrary packet strings', tests, flush=True)
    for length in (1, 2, 3, 4, 5, 6, 7, 8):
        gaps = [length*int(x) for x in alg.EXAMPLE*8]
        word = encode(gaps[:292])
        path = alg.assemble(word, 0, 4)
        raw = audit(word, path)
        geom = raw+292-sum(x > 0 for x in gaps[:292])
        assert geom == 1188
        assert audit(word, alg.rigid_layers.optimize(word, path)) >= raw
    print('Eight complete central walks with 1,188 geometric edges', flush=True)


def earlier():
    import crossing
    from endpoint_checks import supplement
    from three_level_checks import jumps
    from widening_barrier import prove

    def choices(bits, t):
        for n in range(10, 15):
            x = sum(bits[(t+i) % len(bits)] << i for i in range(n-1))
            for p, j, rows, value in crossing.menu().get((n, x), ()):
                yield p, j, rows[-1], t+n, value

    bits = alg.EXAMPLE*2
    for s, b, h in [(bits, 319, 30), (bits[::-1], 320, 29)]:
        result = prove(s, b, supplement=supplement, triples=jumps,
                       crossing=choices, upper_only=True)
        assert result == (202440, h, b)


if __name__ == '__main__':
    if '--earlier' in sys.argv:
        earlier()
    else:
        geometry()
        dictionary()
        physical()
        parity()
        example()
        uniform_checks.small(solver=alg)
