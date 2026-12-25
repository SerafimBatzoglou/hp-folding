"""Five-plane single-column crossings and the low positive-gap theorem."""

from math import isqrt
from re import finditer

import contour
import linked_sheet
import shells
import vacancy
from fold import score
from overlap import passes

# Weights on CONTOUR at depths 2 to 7, followed by the five-layer slab.
# In the first three depths and the slab, include the additional edge count.
WEIGHTS = (1698, 487, 1830, 1513, 332, 445, 3695)
PRICE = (4490619, 3812095, 1000000)
RATIO = linked_sheet.RATIO


def columns(word):
    """Return (first letter, lower y, upper y), both y coordinates inclusive."""
    n = 0
    for run in finditer('H+', word):
        m = run.end()-run.start()
        count, left = divmod(m, 5)
        short = (5-left) if left >= 3 else 0
        count += int(short > 0)
        start = run.start()
        for j in range(count):
            # Shorten the entry for one hole, or the first internal join for two.
            first = (j == 0 and (short == 1 or (short == 2 and count == 1))
                     or j == 1 and short == 2)
            last = j == 0 and short == 2
            bottom, top = (last, first) if n % 2 else (first, last)
            yield start, -2+bottom, 2-top
            start += 5-first-last
            n += 1
        assert run.end()-start == (0 if short else left)


def slab(word, width=None):
    """A straight crossing of the five-layer slab at each visited (x,z)."""
    w = width if width is not None else 1+isqrt(word.count('H')//3)
    if w <= 0:
        raise ValueError('Need positive width')
    path = []
    for i, (start, low, high) in enumerate(columns(word)):
        z, j = divmod(i, w)
        x = w-1-j if z % 2 else j
        ys = range(low, high+1)[::1-2*(i % 2)]
        if path:
            path.extend(contour.route(path[-1], (x, ys[0], z), start-len(path)))
        else:
            path.extend((x, ys[0], j) for j in range(-start, 0))
        path.extend((x, y, z) for y in ys)
    if not path:
        return [(0, 0, j) for j in range(len(word))]
    x, y, z = path[-1]
    path.extend((x, y, z+j) for j in range(1, len(word)-len(path)+1))
    return path


def direct(word):
    return max((slab(word), contour.direct(word)), key=lambda path: score(word, path))


def block(word, w, t):
    return max((linked_sheet.block(word, w, t), slab(word)), key=lambda path: score(word, path))


def new_class(word):
    h, g, _, _ = contour.shelf.stats(word)
    return 20*g <= 3*h


def covered(word):
    return new_class(word) or linked_sheet.covered(word)


def fast(word):
    path = linked_sheet.fast(word)
    if passes(word, score(word, path), (3, 4)):
        return path
    path = max((path, slab(word)), key=lambda candidate: score(word, candidate))
    if word.count('H') >= 512 and not passes(word, score(word, path), (3, 4)):
        path = vacancy.improve(word, path, lambda s, w, t: slab(s), block)
    return path


def solve(word):
    """All lengths. The bounded-H fallback may be extremely expensive."""
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, RATIO):
        return path
    return shells.exact(word)
