"""FCC folding with few overlapping triples of positive gaps. See PAIR_GROUPS.md."""

from fold import score
import guarded
from overlap import passes
import retained
import shells
import three_gaps as previous


def triples(word):
    groups, _, _ = retained.groups(word)
    return sum(max(0, n-2) for _, n in groups)


def lower(word):
    h = word.count('H')
    if h < 273:
        return 0
    groups, _, _ = retained.groups(word)
    raw = 741*h-330*len(groups)-5562*triples(word)-28257
    return max(previous.lower(word), (raw+199)//200)


def new_class(word):
    h, t = word.count('H'), triples(word)
    return h > 0 and (t**10 <= h**9 or 100000000*t <= h)


def covered(word):
    return new_class(word) or previous.covered(word)


def fast(word):
    if not new_class(word) or word.count('H') < 273:
        return previous.fast(word)
    trial = retained.direct(word)
    if passes(word, score(word, trial), (3, 4)):
        return trial
    path = max((trial, previous.fast(word)), key=lambda p: score(word, p))
    if word.count('H') >= 512 and not passes(word, score(word, path), (3, 4)):
        return retained.improve(word, path)
    return path


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
