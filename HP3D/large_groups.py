"""Strip estimate for long runs of positive gaps, with optional compression."""

from fold import score, split
import guarded
import interval_triples as previous
import octahedral
from overlap import passes
import retained
import shells

LOSS = 28235
RESTART = 4760


def value(flags):
    """Maximize 730 h' - 110 g' - 4760 b' over partitions of gap flags."""
    # State 6 covers both long groups and the exempt initial fragment.
    prev = [None]*6+[0]
    before = None
    older = None
    for bit in flags:
        row = [None]*7

        def put(i, val):
            if row[i] is None or row[i] < val:
                row[i] = val

        for i, val in enumerate(prev):
            if val is None:
                continue
            if bit:
                put(min(6, i+1), val+620)
            else:
                put(0, val+730-(RESTART if 0 < i < 6 else 0))
        if before is not None:
            if older is None:
                older = [None]*7
            for i, val in enumerate(before):
                if val is not None and (older[i] is None or older[i] < val):
                    older[i] = val
            for i, val in enumerate(older):
                if val is not None:
                    put(min(6, i+1), val+620)
        before, prev = prev, row
    return max(val+730-(RESTART if 0 < i < 6 else 0)
               for i, val in enumerate(prev) if val is not None)


def data(word):
    h = word.count('H')
    if not h:
        return 0, 0, 0, 0, 0
    gaps = split(word)[1]
    flags = [int(n > 0) for n in gaps]
    r = sum(x and (not i or not flags[i-1]) for i, x in enumerate(flags))
    price = max(value(flags), value(reversed(flags)))
    return h, sum(flags), r, sum(n >= 2 for n in gaps), price


def test(h, g, r, ell, price):
    return h > 0 and 100*(2*price-1500*h+150*g+225*(r+ell)) >= h


def new_class(word):
    return test(*data(word))


def lower(word):
    h, _, _, _, price = data(word)
    return max(0, (price-LOSS+199)//200) if h >= 273 else 0


def sufficient(word):
    return word.count('H') >= 273 and 4*lower(word) >= 3*octahedral.upper(word)


def covered(word):
    return new_class(word) or previous.covered(word)


def fast(word):
    if word.count('H') < 273 or not (new_class(word) or sufficient(word)):
        return previous.fast(word)
    trial = retained.direct(word)
    if passes(word, score(word, trial), (3, 4)):
        return trial
    return max((trial, previous.fast(word)), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
