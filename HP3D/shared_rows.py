"""Individual H's for the first return and runs for the longer one.

SHARED_ROWS proves the core bounds. SHARED_GAIN gives the all-length ratio.
"""

from functools import partial

import flag_cycles
from fold import score
import moving_cuts
from moving_cuts import covered, passes, upper
from overlap_rows import choose, describe as original, face
import prism_rows as prism
import run_stacks
import shells
import sliding_rows as rows
import trim_stacks as old

RATIO = 467, 625
describe = partial(original, count_pair=True)


def partition(word, side, w, s, limit=0):
    return rows.partition(word, side, w, s, limit, planner=prism.layout, describe_row=describe)


def local(word, w, s):
    return rows.place(word, w, s, 0, partition, choose, face)


def block(word, w, s):
    paths = [old.block(word, w, s), local(word, w, s)]
    # combined_runs.best uses the earlier reserve. The new comparison
    # needs the strip even when that predictor picked a different walk.
    if word.count('H') >= run_stacks.MINIMUM:
        paths.append(run_stacks.direct(word))
    return max(paths, key=lambda p: score(word, p))


def fast(word):
    prior = moving_cuts.fast(word)
    if word.count('H') < 512 or passes(word, score(word, prior), RATIO):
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
