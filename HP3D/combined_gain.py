"""Try the extra run competitor on every eligible core. See COMBINED_GAIN.md."""

import combined_runs
from combined_runs import block, covered, passes, upper
import flag_cycles
from fold import score
import shells

RATIO = 2987, 4000


def fast(word):
    prior = combined_runs.fast(word)
    if word.count('H') < 512 or passes(word, score(word, prior), RATIO):
        return prior
    indices = [i for i, c in enumerate(word) if c == 'H']
    trial = flag_cycles.piece(word, indices, block)
    return max((prior, trial), key=lambda p: score(word, p))


def solve(word):
    walk = fast(word)
    value = score(word, walk)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return walk
    return shells.exact(word)
