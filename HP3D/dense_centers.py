"""Local density boxes with few long-to-HH adjacencies. See DENSE_CENTERS.md."""
from math import isqrt

from fold import score, split
import nine as old
from nine import RATIO, block, fast, passes, upper
import shells


# Lower and upper positive frequency, lower and upper group frequency,
# upper long frequency, all per thousand gaps.
BOXES = (
    (320, 600, 0, 100, 210),
    (350, 650, 15, 95, 215),
    (400, 600, 0, 100, 220),
    (400, 600, 25, 100, 230),
    (400, 600, 30, 100, 235),
    (450, 600, 35, 100, 240),
    (480, 560, 45, 100, 246),
    (500, 540, 45, 90, 247),
)


def distance(gaps, boxes=BOXES):
    n = len(gaps)
    g = 1000*(n-gaps.count(0))
    r = 1000*sum(k > 0 and (not i or not gaps[i-1]) for i, k in enumerate(gaps))
    x = 1000*sum(k > 1 for k in gaps)
    return min(max(0, a*n-g, g-b*n, c*n-r, r-d*n, x-e*n)
               for a, b, c, d, e in boxes)


def new_class(word, boxes=BOXES):
    gaps = split(word)[1]
    h = 1+len(gaps)
    if h < 2:
        return False
    bad = sum((a == 0 and b >= 2) or (b == 0 and a >= 2)
              for a, b in zip(gaps, gaps[1:]))
    if bad > isqrt(h):
        return False
    for j in range(9, h.bit_length()):
        size = 1 << j
        slack = 1000*(20002+isqrt(size))
        if any(distance(gaps[i:i+size-3], boxes) > slack for i in range(0, h-size+1, size)):
            return False
    return True


def covered(word):
    return new_class(word) or old.covered(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
