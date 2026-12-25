"""Overlapping H triples in the two-row returns of PRISM_ROWS. See OVERLAP_TUBE.md."""

from functools import partial

import flag_cycles
from fold import score
import mixed_tubes as old
from mixed_tubes import RATIO, passes, upper
import overlap_tube
import prism_rows as prism
from prism_rows import choose
from ridge_slots import allowance
from shelf import stats
import shells
import sliding_rows as rows


long_path = partial(prism.long_path, build=overlap_tube.tube)
describe = partial(prism.describe, credit=lambda k: (k-3)//2)


def link(a, b, letters, style):
    if style == 2:
        return long_path(a, b, letters)
    return prism.link(a, b, letters, style)


def partition(word, side, w, s, limit=0):
    return rows.partition(word, side, w, s, limit, planner=prism.layout, describe_row=describe)


def face(word, side, data, w, offsets):
    selected = prism.choices(data, side, w, offsets)
    return rows.assemble(word, side, data, w, offsets, selected, link,
                         traverse=prism.visit, connect=prism.bridge)


def local(word, w, s):
    return rows.place(word, w, s, 0, partition, choose, face)


def block(word, w, s):
    return max((old.block(word, w, s), local(word, w, s)), key=lambda p: score(word, p))


def new_class(word):
    h, g, r, ell = stats(word)
    if not h:
        return False
    bound = 20*h-2*g-3*(r+ell)-allowance(g, r, ell)
    return 4544299*h-4260000*g-4447500*r >= 187500*bound


def covered(word):
    return new_class(word) or old.covered(word)


def fast(word):
    prior = old.fast(word)
    if word.count('H') < 512 or not new_class(word) or passes(word, score(word, prior), (3, 4)):
        return prior
    ids = [i for i, a in enumerate(word) if a == 'H']
    trial = flag_cycles.piece(word, ids, block)
    return max((prior, trial), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
