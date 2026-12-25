"""Price two-H runs separately in the surface slab. See SLAB_MIX.md."""
import crossing
import flag_cycles
from fold import score, split
import ridge_gain
from ridge_gain import RATIO, passes, upper
from ridge_slots import allowance
import shells
import surface_shift

# For each (a,b) the keys are k, mode, rebate, L, P, S0, S1, R0.
PRICES = ((4601636907, 5751791226), (4627152054, 6779734661),
          (4566214561, 4566214561))
WEIGHTS = (
    {(3, 2, 0, 14, 2, 0, 0, 3): 99833,
     (3, 2, 0, 15, 2, 0, 0, 3): 434219,
     (4, 1, 0, 9, 1, 3, 0, 0): 101746,
     (5, 1, 0, 12, 0, 5, 2, 2): 195940,
     (8, 0, 2, 12, 0, 9, 9, 0): 105628,
     (12, 0, 2, 3, 0, 3, 3, 0): 62634},
    {(3, 1, 0, 14, 1, 0, 0, 0): 424679,
     (4, 1, 0, 12, 1, 7, 0, 0): 194447,
     (5, 0, 0, 9, 0, 6, 3, 0): 3458,
     (5, 1, 0, 9, 0, 5, 3, 0): 84993,
     (6, 2, 0, 7, 0, 3, 1, 2): 136975,
     (8, 0, 2, 8, 0, 9, 9, 0): 35917,
     (12, 0, 0, 0, 0, 0, 0, 0): 11049,
     (12, 0, 2, 0, 0, 0, 0, 0): 108482},
    {(3, 2, 0, 17, 3, 0, 0, 5): 428092,
     (3, 2, 0, 17, 3, 0, 0, 6): 258476,
     (5, 2, 0, 13, 0, 4, 1, 3): 163278,
     (6, 0, 1, 7, 1, 8, 4, 0): 64684,
     (8, 0, 2, 13, 0, 10, 10, 0): 54974,
     (10, 0, 2, 4, 0, 5, 5, 0): 30496})


def counts(word):
    gaps = split(word)[1]
    s = ''.join('1' if k else '0' for k in gaps)
    return (word.count('H'), s.count('1'), (s+'0').count('10'),
            sum(k >= 2 for k in gaps), sum(s.startswith('101', j) for j in range(len(s))))


def new_class(word):
    h, g, r, ell, y = counts(word)
    q = max(a*(h-g)-b*r+(b-a)*y for a, b in PRICES)
    four = 20*h-2*g-3*(r+ell)-allowance(g, r, ell)
    return h > 0 and 16*q >= 3*10**9*four+16000*h


def covered(word):
    return new_class(word) or ridge_gain.covered(word)


def block(word, w, t):
    best = crossing.block(word, w, t)
    value = score(word, best)
    for table in WEIGHTS:
        for key in table:
            walk = surface_shift.slab(word, key, local=True)
            trial = score(word, walk)
            if trial > value:
                best, value = walk, trial
    return best


def fast(word):
    prior = ridge_gain.fast(word)
    if word.count('H') < 512 or passes(word, score(word, prior), (3, 4)):
        return prior
    ids = [i for i, c in enumerate(word) if c == 'H']
    trial = flag_cycles.piece(word, ids, block)
    return max((prior, trial), key=lambda path: score(word, path))


def solve(word):
    walk = fast(word)
    value = score(word, walk)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return walk
    return shells.exact(word)
