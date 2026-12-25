"""Compete on the distribution of HH runs with one extra donor column."""

import borrow_slab
import compression_gain
import core_returns
import deep_return
import flag_cycles
from fold import score
import odd_slab
import paired_rows
from paired_rows import covered, passes, upper
import shells
import squeeze

RATIO = 14931, 20000


def prepare(word, w):
    config = deep_return.prepare(word, w)
    if config is None:
        return None
    tiles = config[0][0]
    pairs = {t for t in range(1, len(tiles))
             if 'HH' in word[tiles[t-1][0]+tiles[t-1][3]:tiles[t][0]]}
    return config, pairs


def trial(params, w, offset, dz):
    config, pairs = params
    credit = {}
    for side, size, _, labels in config[3]:
        for i, (tile, direction, _) in labels.items():
            if tile not in pairs:
                continue
            row, col = divmod(i+offset, w)
            if not (6 <= col <= w-8 and 6 <= i < size-7):
                continue

            def clear(z, extra):
                j = i+2*(w-1-col) if dz == z*side else i-2*(col+1)
                # The target row has the opposite direction in face order.
                sign = side*(1 if row % 2 else -1)
                lo = j-int(extra*sign < 0)
                hi = j+1+int(extra*sign > 0)
                return 5 <= lo and hi < size-5 and all(
                    x not in labels for x in range(lo-1, hi+1))

            if direction == 1:
                # This path stays in its own row, irrespective of donors.
                amount = 3*clear(1, -1)+clear(-1, 0)
            else:
                amount = 4*clear(-1, 1)
            if amount:
                credit[tile] = amount
    return odd_slab.transverse(config[2], w, offset, dz)+sum(credit.values()), credit


def deep(word, w):
    params = prepare(word, w)
    if params is None:
        return [(0, 0, j) for j in range(len(word))]
    best = None
    for b in range(2*w):
        for dz in (-1, 1):
            val, credit = trial(params, w, b, dz)
            if best is None or best[0] < val:
                best = val, b, dz, credit
    return deep_return.place(word, params[0], w, *best[1:])


def matched_data(word):
    tiles, holes, runs, size = paired_rows.layout(word)
    requests = {}
    for t in range(1, len(tiles)):
        a, _, prev, length = tiles[t-1]
        b, off, d, _ = tiles[t]
        if a+length == b:
            continue
        letters = word[a+length:b]
        special = letters == 'PHP' and prev[-1] == d[0] == 1
        requests[off-1] = t, 1 if special else -1, min(2, letters.count('H'))
    return tiles, holes, requests, 2*size-len(holes)


def matched(word, w):
    data = matched_data(word[:max(0, len(word)-(w+6+word.count('H')//w))])
    if w < 16 or len(data[0]) < 8:
        return [(0, 0, j) for j in range(len(word))]
    k, sides = borrow_slab.faces(data, local=True)
    best = None
    for b in range(2*w):
        for sign in (-1, 1):
            val, chosen = borrow_slab.transfers(sides, w, b, sign, margin=6)
            if best is None or best[0] < val:
                best = val, b, sign, chosen
    _, b, sign, chosen = best
    path = borrow_slab.build(word, data, k, w, b, sign, chosen, visit=squeeze.visit)
    return core_returns.finish(word, path, data, sides, w, b, sign)


def block(word, w, t):
    return max((compression_gain.block(word, w, t), paired_rows.slab(word, local=True),
                matched(word, w), deep(word, w)), key=lambda path: score(word, path))


def fast(word):
    path = paired_rows.fast(word)
    if word.count('H') < 512 or passes(word, score(word, path), RATIO):
        return path
    indices = [i for i, a in enumerate(word) if a == 'H']
    extra = flag_cycles.piece(word, indices, block)
    return max((path, extra), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    val = score(word, path)
    if passes(word, val, (3, 4)) or (not covered(word) and passes(word, val, RATIO)):
        return path
    return shells.exact(word)
