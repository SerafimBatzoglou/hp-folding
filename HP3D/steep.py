"""The 744 strip and singleton projection. See STEEP.md."""

from fractions import Fraction as F

import crossing
from fold import score
import rail_sheet
from rail_sheet import passes, upper
import rebate
from ridge_slots import allowance
import shells
from singleton_sheet import counts, estimate, project

RATIO = (373, 500)


def new_class(word):
    h, g, r, ell, y = counts(word)
    if not h:
        return False
    strip = F(744*h-138*g-145*r, 200)
    sheet = estimate(h, g, r, y)
    bound = 20*h-2*g-3*(r+ell)-allowance(g, r, ell)
    return 10**6*(16*max(strip, sheet)-3*bound) >= 16*h


def covered(word):
    return new_class(word) or rail_sheet.covered(word)


def fast(word):
    path = rail_sheet.fast(word)
    if passes(word, score(word, path), (3, 4)) or not new_class(word):
        return path
    reduced = project(word)
    if reduced.count('H') >= 64:
        path = max((path, rebate.rebate(reduced)), key=lambda w: score(word, w))
    if word.count('H') >= 473 and not passes(word, score(word, path), (3, 4)):
        path = max((path, crossing.guarded_strip(word)), key=lambda w: score(word, w))
    return path


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
