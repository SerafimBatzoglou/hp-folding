"""Allow linearly many matched longs in the dense sheet comparison."""
from math import isqrt

from bypass import masks
from fold import score, split
import shells
import streak_returns as old
from streak_returns import RATIO, block, fast, passes, upper

# Intervals in thousandths for reservations and positive groups, upper
# bound for misses in thousandths, match allowance in hundred-thousandths.
BOXES = (
    (500, 540, 45, 95, 248, 46),
    (515, 535, 46, 81, 248, 54),
    (510, 540, 46, 81, 249, 28),
    (520, 535, 47, 62, 249, 36),
    (480, 560, 45, 100, 245, 96),
    (400, 600, 30, 100, 230, 208),
    (350, 440, 40, 70, 230, 99),
    (350, 400, 45, 75, 225, 159),
    (320, 600, 0, 100, 200, 267),
    (480, 560, 45, 100, 240, 207),
    (350, 440, 40, 75, 220, 228),
)


def counts(gs):
    need, used = masks(gs)
    groups = sum(k > 0 and (not i or not gs[i-1]) for i, k in enumerate(gs))
    return sum(used), groups, sum(need)


def allowance(gs, slack):
    n = len(gs)
    m, r, x = (1000*z for z in counts(gs))
    return max((k for a, b, c, d, e, k in BOXES
                if max(a*n-m, m-b*n, c*n-r, r-d*n, x-e*n) <= 1000*slack),
               default=-1)


def new_class(word):
    gs = split(word)[1]
    h = len(gs)+1
    if h < 2:
        return False
    matches = sum(k >= 2 for k in gs)-sum(masks(gs)[0])
    for j in range(9, h.bit_length()):
        size = 1 << j
        total = 0
        for i in range(0, h-size+1, size):
            k = allowance(gs[i:i+size-3], 20002+isqrt(size))
            if k < 0:
                return False
            total += k
        if matches*100000 > size*total+100000*(size+isqrt(h)):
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
