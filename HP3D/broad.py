"""Thirteen broad all-H rows in the retained strip. See BROAD.md."""
from functools import cache

import crossing
import flag_cycles
import flank
from fold import score
import isolated_gain
from isolated_gain import RATIO, passes, upper
import lookahead
import retained
from shelf import stats
import shells
from terraces import BAR
import widening

N = 736


@cache
def catalogue():
    data = list(lookahead.catalogue())
    for row in flank.ROWS[4:]:
        extra = frozenset((x, y, 0) for x, y in row).difference(BAR)
        data.append((len(row), row[-1][0]+1, frozenset([0]), (extra, extra)))
    assert len(data) == N
    return tuple(data)


def layer(j, p, z, gaps):
    if j < retained.N:
        return lookahead.layer(j, p, z, gaps)
    assert not any(gaps)
    return flank.layer(j-retained.N+4, p, z)


def credit(p, j, growth=False):
    return lookahead.credit(p, j, growth, shapes=catalogue)


def moves(positions, index, t, trace=False):
    yield from retained.placements(positions, index, t, trace)
    span = index[0][t]
    for j in range(retained.N, N):
        k = catalogue()[j][0]
        if k <= span:
            yield (j,), t+k, 0, ((t, t+k),) if trace else ()


def plan(positions):
    if len(positions) < 273:
        raise ValueError('Need at least 273 H sites')
    index = retained.starts(positions)
    values = retained.layer(positions, index, 0, None, moves=moves, count=N, credit=credit)
    result = retained.trace(positions, index, [values], moves=moves, credit=credit)
    if len(result[1]) < 8:
        assert result[0] == 728
        return 728, [0]*91, positions[:273]
    return result


def path(kept, rows):
    rows = rows+[0]*((3-len(rows)) % 4)
    gaps = [j-i-1 for i, j in zip(kept, kept[1:])]
    sites, lanes = lookahead.build(gaps, rows, shapes=catalogue, get_layer=layer)
    out = [sites[0]]
    for start, end, length, lane in zip(sites, sites[1:], gaps, lanes):
        out.extend(widening.routing(start, end, length, lane))
        out.append(end)
    return out


def direct(word):
    return widening.guarded_strip(word, optimizer=plan, builder=path)


def block(word, w, t):
    return max((crossing.block(word, w, t), direct(word)), key=lambda walk: score(word, walk))


def new_class(word):
    h, g, r, _ = stats(word)
    return h > 0 and g >= 19*r


def covered(word):
    return new_class(word) or isolated_gain.covered(word)


def fast(word):
    walk = isolated_gain.fast(word)
    if word.count('H') < 473 or not new_class(word) or passes(word, score(word, walk), (3, 4)):
        return walk
    best = max((walk, direct(word)), key=lambda x: score(word, x))
    if word.count('H') < 512 or passes(word, score(word, best), (3, 4)):
        return best
    ids = [i for i, a in enumerate(word) if a == 'H']
    trial = flag_cycles.piece(word, ids, block)
    return max((best, trial), key=lambda x: score(word, x))


def solve(word):
    walk = fast(word)
    value = score(word, walk)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return walk
    return shells.exact(word)
