"""Local exception costs on arbitrary retained strips. See RUN_DEBIT.md."""

from fold import score
import guarded
import octahedral
from overlap import passes
import retained
import shells
import short_runs

# Charge in 1/200 contact for each internal HH spacing of length z.
COST = (0, 0, 751, 938, 938, 0, 751, 938, 938, 1689, 1876, 1876, 938,
        1689, 1876, 1876, 2627, 2640, 2640, 1876, 2627)


def counts(word):
    groups, tail, ell = retained.groups(word)
    h = word.count('H')
    if not groups:
        return h, 0, 0, 0, 0, 0
    start = groups[0][0]
    first = sum(751 if z == 6 else 938 if z <= 12 else 1320
                for z in (start, tail) if z >= 6)
    second = 300*int(min(start, tail) >= 6)
    for z, _ in groups[1:]:
        first += COST[z] if z < len(COST) else 2640
        second += 300*(z >= 6)
    return h, sum(u for _, u in groups), len(groups), ell, first, second


def comparison(data):
    h, g, r, ell, first, second = data
    for x, k in ((751*h-187*g-first, 29153), (726*h-107*g-74*r-second, 29078)):
        yield 2*x-75*(20*h-2*g-3*(r+ell)), x-k


def lower(word):
    """Guaranteed contacts for retained.direct (better orientation by plan)."""
    data = counts(word)
    if data[0] < 273:
        return 0
    return max(0, (max(t for _, t in comparison(data))+199)//200)


def sufficient(word):
    return word.count('H') >= 273 and 4*lower(word) >= 3*octahedral.upper(word)


def new_class(word):
    data = counts(word)
    return data[0] > 0 and 10*max(q for q, _ in comparison(data)) >= data[0]


def covered(word):
    return new_class(word) or short_runs.covered(word)


def fast(word):
    trial = None
    if word.count('H') >= 273 and (new_class(word) or sufficient(word)):
        trial = retained.direct(word)
        if passes(word, score(word, trial), (3, 4)):
            return trial
    path = short_runs.fast(word)
    if trial is not None and score(word, trial) > score(word, path):
        return trial
    return path


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
