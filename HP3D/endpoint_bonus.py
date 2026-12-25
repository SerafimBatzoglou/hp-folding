"""Earn contacts to retained stations from H's inside the P detours."""

from collections import defaultdict
from functools import cache
from pathlib import Path

import flag_cycles
from fold import score, split
import lookahead
import mixed_tiles
from overlap import passes
import retained
import scales
import shells
import strip_gate
import uniform
import widening

LOSS = 347
PERIODS = ('000000000000000001011111101011011111101',
           '00000000000000000101111111010011011111101')
ROTATIONS = (27, 28)
TILES = (((48, 6), (103, 15), (104, 14), (1, 4)),
         ((52, 7), (103, 15), (104, 15), (1, 4)))


def payments():
    """Key by shape, retained interior and gap. Columns are for 00, 01 and 10."""
    data = {}
    with Path(__file__).with_name('endpoint_credits.txt').open() as f:
        count = int(next(f))
        for line in f:
            j, m, i, a, b, c = map(int, line.split())
            data[j, m, i] = (a, b, c)
    if len(data) != count or count != 47658:
        raise ValueError('Incomplete endpoint credits')
    return data


@cache
def extra():
    """One dictionary per original interior length. First flag is low bit."""
    table = [defaultdict(dict) for _ in range(21)]
    bonus = payments()
    for j, (k, masks) in enumerate(retained.catalogue()[:113]):
        for mask in masks:
            def visit(i, n, bits, drop, pay):
                if i == k-1:
                    if drop:
                        group = table[n][bits]
                        if j not in group or group[j][0] < pay:
                            group[j] = pay, drop
                    return
                flag = mask >> i & 1
                visit(i+1, n+1, bits+(flag << n), drop, pay)
                if flag:
                    for pair, credit in zip((0, 2, 1), bonus[j, mask, i]):
                        if credit:
                            visit(i+1, n+2, bits+(pair << n),
                                  drop | (2 << n), pay+credit)
            visit(0, 0, 0, 0, mask.bit_count())
    return table


def moves(positions, index, t, trace=False):
    yield from retained.placements(positions, index, t, trace)
    table = extra()
    bits = 0
    for n in range(1, min(len(table), len(positions)-t)):
        bits |= (positions[t+n] > positions[t+n-1]+1) << (n-1)
        for j, (pay, drop) in table[n].get(bits, {}).items():
            runs = (tuple((i+t, i+t+1) for i in range(n+1) if not (drop >> i & 1))
                    if trace else ())
            yield (j,), t+n+1, pay, runs


def plan(positions, *, recover=True, triples=None):
    if len(positions) < 3:
        return (0, [], []) if recover else 0
    index = retained.starts(positions)
    layer = retained.layer(positions, index, 0, None, growth=True, moves=moves, triples=triples)
    if recover:
        result = retained.trace(positions, index, [layer], growth=True, moves=moves, triples=triples)
        if len(positions) >= 273 and len(result[1]) < 8:
            # A tie at 728 can always use the first 273 consecutive ranks.
            assert result[0] == 728
            return 728, [0]*91, positions[:273]
        return result
    return layer[0][0][0]-2


def guarded_strip(word):
    return widening.guarded_strip(word, optimizer=plan)


def rate(flags):
    positions = [0]
    for bit in flags:
        positions.append(positions[-1]+1+bit)
    return plan(positions, recover=False)


def deficit(flags):
    g = sum(flags)
    r = sum(b and (not j or not flags[j-1]) for j, b in enumerate(flags))
    def cost(v):
        return mixed_tiles.shortfall(len(flags)+1, g, r, v)
    d = cost(rate(flags))
    return min(d, cost(rate(flags[::-1]))) if d else 0


def tile_value(flags, rows):
    """Return the augmented cyclic score, or None on illegal row specifications."""
    if not flags or flags[-1] != 1 or not rows or len(rows) % 2:
        return None
    if any(x not in (0, 1) for x in flags):
        return None
    t = amount = 0
    prev = rows[-1][0]
    for p, (j, d) in enumerate(rows):
        if not (0 <= j < retained.N and 0 <= prev < retained.N and d >= 3):
            return None
        if t+d > len(flags):
            return None
        bits = sum(x << i for i, x in enumerate(flags[t:t+d-1]))
        k, masks = retained.catalogue()[j]
        if d == k and bits in masks:
            pay = bits.bit_count()
        elif d <= len(extra()) and j in extra()[d-1].get(bits, {}):
            pay = extra()[d-1][bits][j][0]
        else:
            return None
        credit = lookahead.credit(p % 2, j, bool(flags[t-1]))[prev]
        if credit == 255:
            return None
        amount += credit+pay+flags[t+d-1]
        t += d
        prev = j
    return amount if t == len(flags) else None


def tile(flags, rows):
    amount = tile_value(flags, rows)
    g = sum(flags)
    r = sum(flags[i-1] > x for i, x in enumerate(flags))
    return amount is not None and not mixed_tiles.shortfall(len(flags), g, r, amount)


def covered(word):
    return uniform.covered(word) or ('H' in word and strip_gate.qualifies(
        [int(g > 0) for g in split(word)[1]], deficit))


def block(word, w, t):
    return max((widening.block(word, w, t), guarded_strip(word),
                scales.upright(guarded_strip(word[::-1])[::-1])),
               key=lambda p: score(word, p))


def fast(word):
    path = uniform.fast(word)
    if word.count('H') < 512 or passes(word, score(word, path), (3, 4)):
        return path
    ids = [i for i, x in enumerate(word) if x == 'H']
    trial = flag_cycles.piece(word, ids, block)
    return max((path, trial), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, uniform.RATIO)):
        return path
    return shells.exact(word)
