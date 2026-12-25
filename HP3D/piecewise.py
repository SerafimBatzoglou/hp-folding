"""Fold clusters of long gaps separately. See PIECEWISE.md."""

from itertools import groupby
from math import isqrt

import contour
from fold import diff, move, score, split
import guarded
import octahedral
from overlap import passes
import priority
import shells
import variable


def pieces(word):
    """Yield half-open letter ranges and the flag of their outgoing gaps."""
    start, gaps, _ = split(word)
    if start == len(word):
        return
    for long, runs in groupby(gaps+[0], lambda q: q >= 2):
        end = start
        for q in runs:
            stop = end+1
            end = stop+q
        yield start, stop, long
        start = end


def candidates(part, long):
    if long:
        yield variable.direct(part, 4)
        return
    m = part.count('H')
    yield variable.direct(part, max(4, 1+isqrt((m-1)//2)))
    w = 1+isqrt((m-1)//9)
    for k in (2, 4):
        yield contour.pack(part, k, w, 2*w+2+m//(2*(k-1)*w))


def direct(word):
    path = []
    x, y, z = 0, 0, -1
    for start, stop, long in pieces(word):
        part = word[start:stop]
        local = max(candidates(part, long), key=lambda p: score(part, p))
        gap = start-len(path)
        path.extend((x, y, z+i+1) for i in range(gap))
        shift = diff((x, y, z+gap+1), local[0])
        path.extend(move(p, shift) for p in local)
        x, y, z = path[-1]
    path.extend((x, y, z+i+1) for i in range(len(word)-len(path)))
    return path


def test(h, l, j, finite):
    """Finite version pays for one more piece, limiting one reserves h/10000."""
    n = h-l
    t = j+int(finite)
    e = 51250*l-1836*n-82*60000*t-(0 if finite else 6*h)
    return e >= 0 and e*e >= 144*60000**2*n*t


def sufficient(word):
    h, _, _, l, j = variable.counts(word)
    return not h or test(h, l, j, True)


def new_class(word):
    h, _, _, l, j = variable.counts(word)
    return test(h, l, j, True) or test(h, l, j, False)


def covered(word):
    return new_class(word) or priority.covered(word)


def fast(word):
    path = direct(word)
    value = score(word, path)
    if sufficient(word) or 4*value >= 3*octahedral.upper(word):
        return path
    best = priority.fast(word)
    return best if score(word, best) >= value else path


def solve(word):
    path = fast(word)
    value = score(word, path)
    if sufficient(word) or passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, guarded.RATIO):
        return path
    return shells.exact(word)
