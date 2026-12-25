"""Leave only H runs of size at least two on the thick sheet."""
from fractions import Fraction as F

import column_runs
from column_runs import RATIO, passes, upper
import crossing
from fold import score
import rebate
from ridge_slots import allowance
import shells
from slab_mix import counts, PRICES


def project(word):
    """Keep every bead, temporarily changing each isolated H into P."""
    padded = 'P'+word+'P'
    return ''.join('P' if padded[i] == padded[i+2] == 'P' else a
                   for i, a in enumerate(word))


def estimate(h, g, r, y):
    """Best tangent with slope parameter in [0, 1/2], ignoring end corrections."""
    n, b = h-g+r, r+y
    if n <= 3*b:
        return 4*n-r
    return F(17*n-7*b, 4)-r+F(4*b*b, n+b)


def amounts(h, g, r, y):
    a, b = PRICES[1]
    return (estimate(h, g, r, y), F(a*(h-g-y)-b*(r-y), 10**9),
            F(734*h-113*g-122*r, 200))


def new_class(word):
    h, g, r, ell, y = counts(word)
    bound = 20*h-2*g-3*(r+ell)-allowance(g, r, ell)
    return h > 0 and 10**6*(16*max(amounts(h, g, r, y))-3*bound) >= 16*h


def covered(word):
    return new_class(word) or column_runs.covered(word)


def fast(word):
    prior = column_runs.fast(word)
    if not new_class(word) or passes(word, score(word, prior), (3, 4)):
        return prior
    sheet = project(word)
    if sheet.count('H') >= 64:
        prior = max((prior, rebate.rebate(sheet)), key=lambda path: score(word, path))
    if word.count('H') >= 473 and not passes(word, score(word, prior), (3, 4)):
        prior = max((prior, crossing.guarded_strip(word)), key=lambda path: score(word, path))
    return prior


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
