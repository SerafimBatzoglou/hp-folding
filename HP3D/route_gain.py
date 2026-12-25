"""Include the nested returns at every relevant dyadic scale. See ROUTE_GAIN.md."""

import blocked_owner as old
from blocked_owner import block, covered, passes, upper
import flag_cycles
from fold import score
import nested_routes
import shells

RATIO = 3737, 5000


def fast(word):
    path = old.fast(word)
    if word.count('H') < 512 or passes(word, score(word, path), RATIO):
        return path
    ids = [i for i, a in enumerate(word) if a == 'H']
    trial = flag_cycles.piece(word, ids, nested_routes.block)
    return max((path, trial), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
