"""Include the streak returns and owner repairs at every relevant dyadic scale. See MIXED_GAIN.md."""

import clean_runs as old
from clean_runs import block, covered, passes, upper
import flag_cycles
from fold import score
import dense_matches
import shells

RATIO = 1869, 2500


def fast(word):
    path = old.fast(word)
    if word.count('H') < 512 or passes(word, score(word, path), RATIO):
        return path
    ids = [i for i, a in enumerate(word) if a == 'H']
    trial = flag_cycles.piece(word, ids, dense_matches.block)
    return max((path, trial), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
