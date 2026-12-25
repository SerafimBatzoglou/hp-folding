"""Use the componentwise better of the retained menu and the CASCADE sheet."""

import cascade
import paired_runs
import retained
import shells
import vacancy
from fold import score
from overlap import passes

RATIO = (371, 500)
covered = paired_runs.covered


def block(word, w, t):
    paths = retained.block(word, w, t), cascade.sheet(word, w, t)
    return max(paths, key=lambda path: score(word, path))


def fast(word):
    """Keep all earlier classes. Make the additional local choice before joining."""
    path = paired_runs.fast(word)
    if word.count('H') < 512 or passes(word, score(word, path), (3, 4)):
        return path
    return vacancy.improve(word, path, cascade.sheet, block)


def solve(word):
    """Polynomial time. The exact bounded-H branch can be prohibitively costly."""
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, RATIO):
        return path
    return shells.exact(word)
