"""Combine the ridge deduction and the extended strip. See RIDGE_GAIN.md."""

from broad import covered, fast, passes, upper
from fold import score
import shells

RATIO = (7451, 10000)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
