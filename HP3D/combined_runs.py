"""A count guarantee from odd columns, special three-H tiles and long runs."""

from collections import Counter
from re import finditer

import cluster_gain
from fold import score
import odd_mix
import odd_slab
from ridge_slots import allowance
import run_stacks
from shelf import stats
import shells
import variable_slab as old
from variable_slab import RATIO, SCALE, passes, upper

STEP, SIX, STRIP = 4311750, 615110, 64148
WEIGHTS = {
    (4, 7, 3, 2, 0): 47009,
    (5, 14, 3, 8, 3): 132858,
    (7, 14, 3, 6, 6): 37148,
    (10, 9, 9, 4, 4): 24360,
    (11, 14, 9, 4, 4): 9916,
    (12, 21, 5, 4, 4): 24412,
    (17, 1, 37, 0, 0): 6921,
    (17, 56, 2, 0, 0): 7190,
    (18, 56, 10, 0, 0): 11687,
    (19, 26, 26, 0, 0): 8657,
    (20, 28, 32, 0, 0): 4314,
    (20, 29, 32, 0, 0): 6270,
}


def six(m):
    """The shifted six-layer lower estimate at u=10/64, v=3/64."""
    if m < 3:
        return 0
    n = max(2, (m+2)//3)
    q = 3*n-m-int(m == 3)
    return 128*(13765*n-5312*q-2944-7808*(m == 3)+1024*(m <= 4))


def best(word):
    """Compare predictions. Empty key selects six layers, None selects the strip."""
    hist = Counter(len(m[0]) for m in finditer('H+', word))
    value, key = max((sum(c*old.decision(k, m)[0] for m, c in hist.items()), k)
                     for k in WEIGHTS)
    deep = sum(c*six(m) for m, c in hist.items())
    if deep >= value:
        value, key = deep, ()
    strip = SCALE*run_stacks.lower(run_stacks.counts(word))
    return (strip, None) if strip > 200*value else (200*value, key)


def new_class(word):
    h, g, r, ell = stats(word)
    if not h:
        return False
    bound = 20*h-2*g-3*(r+ell)-allowance(g, r, ell)
    linear = 200*STEP*(h-g-r)+STRIP*(720*h-75*g-112*r)
    target = 75*10**6*bound+400*h
    return 2*linear >= target or 2*10**6*best(word)[0] >= SCALE*target


def covered(word):
    return new_class(word) or old.covered(word)


def direct(word, *, local=False):
    key = best(word)[1]
    if key is None and word.count('H') >= run_stacks.MINIMUM:
        return run_stacks.direct(word)
    if key:
        return old.slab(word, key, local=local)
    return odd_mix.local(word) if local else odd_slab.slab(word)


def block(word, w, t):
    return max((cluster_gain.block(word, w, t), direct(word, local=True)),
               key=lambda p: score(word, p))


def fast(word):
    if word.count('H') >= 512 and new_class(word):
        trial = direct(word)
        if passes(word, score(word, trial), (3, 4)):
            return trial
        return max((trial, old.fast(word)), key=lambda p: score(word, p))
    return old.fast(word)


def solve(word):
    walk = fast(word)
    value = score(word, walk)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return walk
    return shells.exact(word)
