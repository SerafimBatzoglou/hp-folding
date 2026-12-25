"""One skipped H per row for the retained strip. See SKIP_STRIP.md."""

from functools import lru_cache

import octahedral
import pivot
import selective
import shells
from fold import score, split
from overlap import passes
from relay import values
from shelf import stats
from switches import menu, shapes

RATIO = (593, 800)
RATES = ((710, 274, 82), (714, 272, 112), (738, 350, 109))
ERROR = (9318, 9354, 9810)


@lru_cache(maxsize=1024)
def options(bits):
    """Shape, original consumption, omitted H offset (0 if none), change in ones."""
    rows = [(j, k, 0, 0) for j, k in menu(bits & 8191)]
    merged = {}
    for i in range(14):
        compressed = (bits % (1 << i)) | (1 << i) | (bits >> (i+2) << (i+1))
        change = 1 - ((bits >> i) & 3).bit_count()
        for j, k in menu(compressed & 8191):
            if i < k and (j not in merged or change > merged[j][3]):
                merged[j] = (j, k+1, i+1, change)
    return rows + list(merged.values())


def plan(gaps):
    """Maximize prefix excess, including the zero exit at the last H."""
    h, n = len(gaps)+1, len(shapes())
    table = [None]*16
    table[h % 16] = [[0]*n for _ in range(2)]
    steps = [None]*h
    bits = 0
    for i in reversed(range(h)):
        bits = (2*bits + int(i+1 < h and gaps[i] > 0)) & 32767
        costs = table[i % 16] = [[0]*n for _ in range(2)]
        trace = steps[i] = bytearray([255, 0])*(2*n)
        for p, best in enumerate(costs):
            credit = values(p, True)
            for j, length, skip, delta in options(bits):
                if i+length > h:
                    continue
                reward = table[(i+length) % 16][1-p][j] + 3*delta - 8*length
                for a, b in enumerate(credit[j]):
                    if b is not None and 3*b + reward > best[a]:
                        best[a] = 3*b + reward
                        off = 2*(p*n+a)
                        trace[off], trace[off+1] = j, skip
    omitted = []
    i = p = a = 0
    while i < h:
        off = 2*(p*n+a)
        a, skip = steps[i][off:off+2]
        if a == 255:
            break
        if skip:
            omitted.append(i+skip)
        i += len(shapes()[a][1])+bool(skip)
        p = 1-p
    assert not omitted or omitted[-1] < h-1
    return table[0][0][0], omitted


def direct(word, choice=None):
    """Choose skips, then optimize the PIVOT walk on the reduced word."""
    h = word.count('H')
    if h < 132:
        raise ValueError("The one-skip construction needs at least 132 H's")
    _, omitted = plan(split(word)[1]) if choice is None else choice
    keep = [True]*h
    for i in omitted:
        keep[i] = False
    return pivot.pivot(selective.relabel(word, keep))


def new_class(word):
    h, _, _, ell = stats(word)
    return 29*ell >= 9*h


def covered(word):
    return new_class(word) or selective.covered(word)


def sufficient(word):
    """Finite certificate for direct alone, with no exact optimization."""
    h, g, r, ell = stats(word)
    if h < 132:
        return False
    if 19185480*ell > 5954049*h + 3245352390:
        return True
    lower = max((3*(a*h - (b-200)*g - c*r) - e - 47800 + 599)//600
                for (a, b, c), e in zip(RATES, ERROR, strict=True))
    return 4*lower >= 3*octahedral.upper(word)


def fast(word):
    path = selective.fast(word)
    if sufficient(word) and not passes(word, score(word, path), (3, 4)):
        return direct(word)
    return path


def solve(word):
    """Polynomial-time portfolio. Exact fallback on bounded H counts can be costly."""
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, RATIO):
        return path
    return shells.exact(word)
