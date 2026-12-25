"""Count runs using at least one double column. See COLUMN_RUNS.md."""

import contract
from fold import score
import priced_slabs
from priced_slabs import RATIO, passes, upper
from ridge_slots import allowance
import shells
from slab_mix import counts


def amounts(h, g, r, ell, y):
    """Lower estimates up to sublinear errors, in billionths of a contact."""
    return (625000*(6679*(h-g)+3914*r-1161*y-5328*(g-ell)),
            4404622612*(h-g)-1769960708*r,
            4627152054*(h-g)-6779734661*r+2152582607*y)


def new_class(word):
    h, g, r, ell, y = counts(word)
    if not h:
        return False
    best = max(amounts(h, g, r, ell, y))
    four = 20*h-2*g-3*(ell+r)-allowance(g, r, ell)
    return 16*best >= 3*10**9*four+16000*h


def covered(word):
    return new_class(word) or priced_slabs.covered(word)


def fast(word):
    path = priced_slabs.fast(word)
    if new_class(word) and not passes(word, score(word, path), (3, 4)):
        return contract.improve(word, path)
    return path


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
