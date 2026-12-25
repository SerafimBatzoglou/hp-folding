"""Insert even stacks at long runs of either flag. See RUN_STACKS.md."""

from functools import cache
from itertools import groupby

import balance
import crossing
import endpoint_bonus
from flank import profile
from fold import score, split
import lookahead
import retained
from ridge_slots import allowance
import shells
import shift_windows as old
from shift_windows import RATIO, passes, upper
from terraces import BAR
import three_levels
import widening

# Triples (depth, left inset, right extension) at base width four.
PROFILES = tuple((d, a, b) for d, ranges in (
    (4, [(0, 2), (0, 3), (0, 3), (3, 3), (3, 3)]),
    (6, [(0, 2), (0, 3), (0, 4), (0, 5), (1, 5)]),
    (8, [(0, 2), (0, 2), (2, 4), (4, 5)]))
    for b, (lo, hi) in enumerate(ranges) for a in range(lo, hi+1))
PATHS = tuple(profile(4, *args) for args in PROFILES)
N = retained.N+len(PATHS)
MINIMUM = 2000
LOSS = 6000


@cache
def catalogue():
    rows = list(lookahead.catalogue())
    for path in PATHS:
        extra = frozenset((x, y, 0) for x, y in path).difference(BAR)
        rows.append((len(path), 4, frozenset({0}), (extra, extra)))
    return tuple(rows)


def layer(j, p, z, gaps):
    if j < retained.N:
        return lookahead.layer(j, p, z, gaps)
    path = PATHS[j-retained.N]
    assert not any(gaps)
    return [(x, y, z) for x, y in path[::1-2*p]], [None]*(len(path)-1)


def credit(p, j, growth=False):
    return lookahead.credit(p, j, growth, shapes=catalogue)


def moves(positions, index, t, trace=False):
    yield from endpoint_bonus.moves(positions, index, t, trace)
    for j, path in enumerate(PATHS, retained.N):
        u = t+len(path)
        if u <= len(positions) and positions[u-1]-positions[t] == len(path)-1:
            yield (j,), u, 0, ((t, u),) if trace else ()


def plan(positions, *, recover=True):
    """Maximize the enlarged strip objective on the original H positions."""
    if len(positions) < 3:
        return (0, [], []) if recover else 0
    index = retained.starts(positions)
    kw = dict(growth=True, moves=moves, triples=crossing.triples(positions),
              credit=credit)
    values = retained.layer(positions, index, 0, None, count=N, **kw)
    if not recover:
        return values[0][0][0]-2
    return retained.trace(positions, index, [values], **kw)


def path(kept, rows):
    return three_levels.path(kept, rows, crossing.paths(), shapes_table=catalogue,
                             get_layer=layer)


def direct(word):
    if word.count('H') < MINIMUM:
        raise ValueError('Use fast below 2,000 H residues')
    return widening.guarded_strip(word, optimizer=plan, builder=path)


def block(word, w, t):
    if word.count('H') < MINIMUM:
        return old.block(word, w, t)
    return max((old.block(word, w, t), direct(word)), key=lambda p: score(word, p))


# The units are 1/200 of a contact. The zero-run credit is the maximum
# of the positive parts of slope*(length-cutoff) for each listed pair.
LINES = {
    744: ((60, 185), (80, 187), (90, 193), (100, 200), (105, 207), (110, 224)),
    720: ((84, 143), (104, 151), (114, 159), (124, 166), (129, 173), (134, 189)),
}


def counts(word):
    _, gaps, _ = split(word)
    flags = ''.join('1' if v else '0' for v in gaps)
    zeros, ones = [], []
    for bit, run in groupby(flags):
        (ones if bit == '1' else zeros).append(sum(1 for _ in run))
    return word.count('H'), sum(ones), len(ones), sum(v >= 2 for v in gaps), zeros, ones


def rewards(zeros, ones):
    packs = sum(max(0, (u-41)//6) for u in ones)
    def extra(a, step):
        return step*packs+sum(max(0, *(s*(z-k) for s, k in LINES[a])) for z in zeros)
    return extra(744, 764), extra(720, 530)


def lower(data):
    """Lower bound on 200 times the direct score, before the constant loss."""
    h, g, r, _, zeros, ones = data
    a, b = rewards(zeros, ones)
    return max(744*h-138*g-145*r+a, 720*h-75*g-112*r+b)


def new_class(word):
    data = counts(word)
    h, g, r, ell = data[:4]
    bound = 20*h-2*g-3*(r+ell)-allowance(g, r, ell)
    return h > 0 and 10000*(4*lower(data)-150*bound) >= 8*h


def covered(word):
    return new_class(word) or old.covered(word) or balance.covered(*balance.counts(word))


def fast(word):
    if word.count('H') >= MINIMUM and new_class(word):
        candidate = direct(word)
        if passes(word, score(word, candidate), (3, 4)):
            return candidate
        return max((candidate, old.fast(word)), key=lambda p: score(word, p))
    return old.fast(word)


def solve(word):
    candidate = fast(word)
    value = score(word, candidate)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return candidate
    return shells.exact(word)
