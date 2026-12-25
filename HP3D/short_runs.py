"""Strip bounds for short spacings, including a charge for exceptions."""

from itertools import groupby

from fold import score, split
import guarded
import octahedral
from overlap import passes
from retained import direct
import shells
import zero_carry

# A, B, C, terminal deduction E from the two grouped prefix searches.
RATES = ((751, 387, 0, 1502), (726, 307, 74, 1452))


def counts(word):
    """H's, positives, groups, longs, long HH stretches, steps in them, exceptions."""
    _, gaps, _ = split(word)
    h = word.count('H')
    r = g = p = mass = 0
    bad = [0, 0]
    t = 0
    for positive, values in groupby(gaps, bool):
        n = sum(1 for _ in values)
        if positive:
            r += 1
            g += n
        else:
            if n >= 6:
                p += 1
                mass += n
            if t and t+n < len(gaps):
                bad[0] += n not in (1, 5)
                bad[1] += n >= 6
        t += n
    return h, g, r, sum(x >= 2 for x in gaps), p, mass, tuple(bad)


def comparison(data):
    h, g, r, ell, p, mass, bad = data
    for (a, b, c, end), exceptions in zip(RATES, bad, strict=True):
        loss = end+3500+3*a
        base = a*h-(b-200)*g-c*r+(780-a)*mass-loss*exceptions
        yield (2*(base-26000*exceptions)-75*(20*h-2*g-3*(r+ell)),
               base-a-loss-26000*p-23400)


def lower(word):
    """Certified number of contacts in the direct retained-H strip."""
    data = counts(word)
    if data[0] < 273:
        return 0
    return max(0, (max(t for _, t in comparison(data))+199)//200)


def sufficient(word):
    return word.count('H') >= 273 and 4*lower(word) >= 3*octahedral.upper(word)


def new_class(word):
    data = counts(word)
    return data[0] > 0 and max(q for q, _ in comparison(data)) >= data[0]


def covered(word):
    return new_class(word) or zero_carry.covered(word)


def fast(word):
    trial = None
    if word.count('H') >= 273 and (new_class(word) or sufficient(word)):
        trial = direct(word)
        if passes(word, score(word, trial), (3, 4)):
            return trial
    path = zero_carry.fast(word)
    if trial is not None and score(word, trial) > score(word, path):
        return trial
    return path


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
