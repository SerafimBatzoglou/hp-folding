"""A three-count criterion for isolated singles and singly flanked long runs."""

from math import isqrt

import even_streaks as old
from even_streaks import block, RATIO, passes, upper
import flag_cycles
from fold import score, split
import shells


# min X, min R, max R (None means unbounded), and the two affine bounds
# on h at F=1, given by value at the corner and slopes in tenths.
RANGES = (
    (5, 1, None, (19, 38, 20), (36, 43, 75)),
    (5, 1, None, (19, 38, 20), (35, 45, 75)),
    (6, 3, None, (22, 37, 20), (56, 44, 75)),
    (5, 1, 4, (19, 38, 0), (35, 43, 80)),
    (6, 3, 6, (22, 38, 0), (56, 43, 80)),
)


def fits(h, x, r, f, tolerance):
    for start, low, high, floor, top in RANGES:
        dx, dr = x-start*f, r-low*f
        if min(dx, dr) < -tolerance or (high is not None and r > high*f+tolerance):
            continue

        def bound(z):
            a, b, c = z
            return 10*a*f+b*dx+c*dr
        if bound(floor)-10*tolerance <= 10*h <= bound(top)+10*tolerance:
            return True
    return False


def flags(gs):
    """Indicators for long gaps, positive groups and runs of longs."""
    if not gs:
        return []
    a = [min(2, k) for k in gs]
    h = len(a)+1
    data = []
    for i, k in enumerate(a):
        prev = a[i-1] if i else 0
        if k == 2:
            if not prev or i+1 == len(a) or not a[i+1]:
                return None
            if prev != 2 and a[i+1] != 2:
                return None
        if k == prev == 1 or k == 2 and prev == 1 and i > 1 and a[i-2]:
            return None
        data.append((k == 2, k > 0 and not prev, k == 2 and prev != 2))
    data.append((False, False, False))
    assert len(data) == h
    return data


def new_class(word):
    data = flags(split(word)[1])
    if not data:
        return False
    for j in range(9, len(data).bit_length()):
        size = 1 << j
        for i in range(0, len(data)-size+1, size):
            x, r, f = map(sum, zip(*data[i:i+size]))
            if not fits(size, x, r, f, 10*isqrt(size)):
                return False
    return True


def covered(word):
    return new_class(word) or old.covered(word)


def fast(word):
    path = old.fast(word)
    if word.count('H') < 512 or passes(word, score(word, path), (3, 4)) or not new_class(word):
        return path
    ids = [i for i, a in enumerate(word) if a == 'H']
    trial = flag_cycles.piece(word, ids, old.sheet)
    return max((path, trial), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
