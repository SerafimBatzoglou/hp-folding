"""Independent FCC endpoint payments and physical checks for the augmented rows."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
import sys

import endpoint_bonus as alg
from fold import score
import lookahead
import relay
import retained
import scales
import strip_machine
import switches
from walk_checks import DELTAS, audit
import widening_barrier

if not __debug__:
    raise RuntimeError("Enable assertions")


def cubic(p):
    x, y, z = p
    return x+y, y+z, z+x


def geometry():
    # For every table entry build all realizations by the switch witnesses.
    values = {}
    tested = 0
    bar = {cubic(p) for p in product(range(3), range(2), (-1, 0, 1))}
    for j, (_, _, plain) in enumerate(switches.shapes()):
        typed = switches.switches().get(j, set())
        for m in set(plain) | set(typed):
            long = m
            while True:
                choice = switches.choose(j, m, long)
                for p in (0, 1):
                    sites, lanes = relay.row(j, choice, p, 0, True)
                    cloud = bar | set(map(cubic, sites))
                    for i, lane in enumerate(lanes):
                        if not (m >> i & 1):
                            continue
                        for col, point in enumerate(lane[:3]):
                            if m in typed and bool(col) != bool(long >> i & 1):
                                continue
                            x, y, z = cubic(point)
                            near = {(x+a, y+b, z+c) for a, b, c in DELTAS}
                            assert (x, y, z) not in cloud
                            if col != 2:
                                assert cubic(sites[i]) in near
                            if col != 1:
                                assert cubic(sites[i+1]) in near
                            val = len(near & cloud)-(1 if col else 2)
                            row = values.setdefault((j, m, i), [99, 99, 99])
                            row[col] = min(row[col], val)
                            tested += 1
                if not long or m not in typed:
                    break
                long = (long-1) & m
    assert {k: tuple(v) for k, v in values.items()} == alg.payments()
    assert max(max(v) for v in values.values()) == 3
    assert all(m.bit_count() <= 7 for _, masks in retained.catalogue() for m in masks)
    bound = max(x for p in (0, 1) for j in range(113)
                for x in lookahead.credit(p, j, True))
    print('Cubic endpoint incidences', tested, 'rows', len(values),
          'maximum incoming credit', bound, flush=True)
    assert bound+8+21 <= 104


def recover():
    # Decode each retained expansion from its original ranks in reverse order.
    bonuses = alg.payments()
    records = 0
    for n, group in enumerate(alg.extra()):
        for bits, options in group.items():
            for j, (value, drop) in options.items():
                k, allowed = retained.catalogue()[j]
                ranks = [i for i in reversed(range(n+1)) if not (drop >> i & 1)]
                assert ranks[0] == n and ranks[-1] == 0 and len(ranks) == k
                spans = [(lo, hi-lo) for hi, lo in zip(ranks, ranks[1:])]
                assert all(d in (1, 2) for _, d in spans)
                m = 0
                for pos, d in spans:
                    m = 2*m+int(d == 2 or bits >> pos & 1)
                assert m in allowed
                fee = 0
                for i, (pos, d) in enumerate(reversed(spans)):
                    if d == 2:
                        pair = bits >> pos & 3
                        assert pair != 3
                        fee += bonuses[j, m, i][(0, 2, 1)[pair]]
                assert fee+m.bit_count() == value
                records += 1
    print('Decoded expansions', records, flush=True)
    assert records == 138169


def supplement(bits, t):
    for n, group in enumerate(alg.extra()):
        key = sum(bits[(t+i) % len(bits)] << i for i in range(n))
        for j, (pay, _) in group.get(key, {}).items():
            yield j, t+n+1, pay


def cycles():
    for s, f, b in zip(alg.PERIODS, (131, 140), (131, F(281, 2)), strict=True):
        for w, target in ((s, f), (s[::-1], b)):
            widening_barrier.prove(w*target.denominator, target.numerator)
            assert strip_machine.cycle(w)[0] == target
    for w, t, rows, value in zip(alg.PERIODS, alg.ROTATIONS, alg.TILES, (132, 142), strict=True):
        widening_barrier.prove(w, value, supplement=supplement, witness=(t, rows))
    pressure = widening_barrier.WORD
    for w in (pressure, pressure[::-1]):
        widening_barrier.prove(w, 131, supplement=supplement)
    wall = '0'*18+'1'*10+'00'+'1'*10
    assert wall[::-1] in wall+wall
    widening_barrier.prove(wall, 137, supplement=supplement)


def samples():
    for w, start, rows in zip(alg.PERIODS, alg.ROTATIONS, alg.TILES, strict=True):
        yield list(map(int, w[start:]+w[:start])), rows


def count(rows):
    # Aggregate by boundary flags, ones, 10 transitions and reward.
    table = Counter({(1, 0, 0, 0): 1})
    for p, (j, d) in enumerate(rows):
        prev = rows[p-1][0]
        local = Counter()
        k, masks = retained.catalogue()[j]
        for mask in range(1 << (d-1)):
            if k == d and mask in masks:
                val = mask.bit_count()
            elif j in alg.extra()[d-1].get(mask, {}):
                val = alg.extra()[d-1][mask][j][0]
            else:
                continue
            for last in (0, 1):
                bits = mask+(last << (d-1))
                r = (bits & ~(bits >> 1)).bit_count()-last
                local[bits & 1, last, bits.bit_count(), r, val+last] += 1
        step = Counter()
        for (left, g, r, pay), n in table.items():
            b = lookahead.credit(p % 2, j, bool(left))[prev]
            if b == 255:
                continue
            for (first, end, x, y, val), mult in local.items():
                step[end, g+x, r+y+(left > first), pay+b+val] += n*mult
        table = step
    size = sum(d for _, d in rows)
    return sum(n for (end, g, r, v), n in table.items()
               if end and 375*v+353*g+364*r >= 1466*size and 993*v+255*g+624*r >= 3550*size)


def reverse_count(rows, geometric):
    """Enumerate original interiors, then build suffixes with their first bit."""
    costs = alg.payments()
    state = Counter({(0, 0, 0, 0): 1})
    for index in reversed(range(len(rows))):
        j, d = rows[index]
        k, masks = retained.catalogue()[j]
        assert k <= d <= k+1
        local = Counter()
        for bits in product(range(2), repeat=d-1):
            best = -1
            if d == k:
                m = sum(x << i for i, x in enumerate(bits))
                if m in masks:
                    best = sum(bits)
            else:
                for i in range(d-2):
                    pair = 2*bits[i]+bits[i+1]
                    if pair == 3:
                        continue
                    retained_bits = bits[:i]+(1,)+bits[i+2:]
                    m = sum(x << t for t, x in enumerate(retained_bits))
                    if m in masks and (bonus := costs[j, m, i][pair]):
                        best = max(best, sum(retained_bits)+bonus)
            if best < 0:
                continue
            for last in ((1,) if index == len(rows)-1 else (0, 1)):
                word = bits+(last,)
                local[word[0], last, sum(word), sum(a < b for a, b in zip(word, word[1:])),
                      best+last] += 1
        new = Counter()
        for (start, last, g, r, pay), ways in local.items():
            for (following, x, y, v), old in state.items():
                new[start, g+x, r+y+(last < following), pay+v] += ways*old
        state = new
    n = sum(d for _, d in rows)
    return sum(f for (_, g, r, v), f in state.items()
               if not alg.mixed_tiles.shortfall(n, g, r, v+geometric))


def counts():
    for (flags, rows), base, total in zip(samples(), (114, 122),
                                           (19333792, 192557516), strict=True):
        pay = [lookahead.credit(i % 2, j)[rows[i-1][0]] for i, (j, _) in enumerate(rows)]
        assert sum(pay) == base and 255 not in pay
        assert count(rows) == reverse_count(rows, base) == total
        print('Both counts', len(flags), total, flush=True)


def physical():
    rng = Random(168)
    sets = list(samples())
    for (flags, rows), v in zip(sets, (132, 142), strict=True):
        assert alg.tile_value(flags, rows) == v and alg.tile(flags, rows)
        print('Tile', len(flags), v, flush=True)
    for i in range(6):
        mix = [sets[i % 2] if i < 4 else rng.choice(sets) for _ in range(18)]
        flags = [x for part, _ in mix for x in part]
        rows = [r for _, row in mix for r in row]
        assert alg.tile(flags, rows)
        floor = alg.tile_value(flags, rows)-97
        positions = [100]
        for bit in flags:
            amount = (1 if i == 0 else 2 if i == 1 else rng.choice([1, 2, 7, 96, 233]))
            positions.append(positions[-1]+1+amount*bit)
        text = ['P']*(positions[-1]+101)
        for t in list(range(100))+positions+list(range(positions[-1]+1, len(text))):
            text[t] = 'H'
        word = ''.join(text)
        objective, rows, keep = alg.plan(positions)
        path = alg.guarded_strip(word)
        value = audit(word, path)
        assert value == score(word, path)
        assert objective == alg.rate(flags) >= floor and value >= objective-alg.LOSS
        print('Physical', i, len(word), len(positions), len(keep), objective, value, flush=True)


def boundaries():
    rng = Random(1680)
    for h in (273, 274, 275, 310, 501):
        gaps = [rng.choice([0, 0, 0, 1, 1, 2, 3, 137]) for _ in range(h-1)]
        pos = [100]
        for m in gaps:
            pos.append(pos[-1]+m+1)
        w = 'H'*101+''.join('P'*m+'H' for m in gaps)+'H'*100
        v, rows, keep = alg.plan(pos)
        p = alg.guarded_strip(w)
        assert len(rows) >= 8 and audit(w, p) == score(w, p) >= v-alg.LOSS
        print('Random', h, v, score(w, p), len(rows), len(keep), flush=True)
    flags = alg.PERIODS[0]*15+alg.PERIODS[1]*15
    w = 'H'*101+''.join('PPH' if b == '1' else 'H' for b in flags)+'H'*100
    ids = [i for i, x in enumerate(w) if x == 'H']
    path = scales.join(w, ids, 512, alg.guarded_strip)
    assert audit(w, path) == score(w, path)
    print('Join', len(ids), score(w, path), flush=True)


if __name__ == '__main__':
    if sys.argv[1:] == ['--cycles']:
        cycles()
    else:
        assert len(sys.argv) == 1
        geometry()
        recover()
        counts()
        physical()
        boundaries()
