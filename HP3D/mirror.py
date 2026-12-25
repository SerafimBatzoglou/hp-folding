"""Optimize the sheet width and starting offset using residue counts. See MIRROR.md."""

from math import isqrt

import bypass
import elbow
import shortcut
from fold import STEPS, move, score, split
from special import site


def intervals(h, w):
    """Geometric edges for each start in one period of the full sheet."""
    period = 4*w
    assert h >= period
    index = {site(i, w): i for i in range(-period, 2*period)}
    before, after = [], []
    for i in range(period):
        p = site(i, w)
        neighbors = [index.get(move(p, step), i) for step in STEPS]
        before.append(sum(j < i for j in neighbors))
        after.append(sum(j > i for j in neighbors))
    turns, end = divmod(h, period)
    edges = turns*(18*w-10)-5*w+2+sum(before[:end])
    for start in range(period):
        yield edges
        edges += before[(start+end) % period]-after[start]


def histogram(mask, modulus):
    counts = [0]*modulus
    for i, bit in enumerate(mask):
        if bit:
            counts[i % modulus] += 1
    return counts


def penalties(demand, reserved):
    """Count possible blocked requests separately for each start class."""
    m = len(demand)
    assert m == len(reserved) and m % 2 == 0
    support = [(i, count) for i, count in enumerate(demand) if count]
    return [sum(min(count, reserved[(-2-2*t-i) % m]) for i, count in support)
            for t in range(m//2)]


def select(gs):
    h = len(gs)+1
    if h < 16:
        raise ValueError('Use the earlier folds below 16 H sites')
    d, r = bypass.masks(gs)
    best = None
    for w in range(2, isqrt(h)+1):
        loss = penalties(histogram(d, 2*w), histogram(r, 2*w))
        for t, e in enumerate(intervals(h, w)):
            candidate = (e-9*loss[t % w], e, w, t)
            if best is None or candidate > best:
                best = candidate
    return best


def certificate(word):
    _, gs, _ = split(word)
    h = len(gs)+1
    if h < 16:
        return None
    g = sum(n > 0 for n in gs)
    l = sum(n > 1 for n in gs)
    r = sum(n > 0 and (not i or gs[i-1] == 0) for i, n in enumerate(gs))
    lower, _, w, t = select(gs)
    return lower-h+1+g, (20*h-8-2*g-3*(l+r))//4, w, t


def mirror(word):
    lead, gs, tail = split(word)
    lower, e, w, t = select(gs)
    chosen, missing = bypass.match(gs, w, t)
    cost, pairs = elbow.cover(gs, w, t, missing)
    assert e-cost >= lower
    return elbow.build(lead, gs, tail, w, t, False, chosen, pairs)


def solve(word):
    best = shortcut.solve(word)
    if word.count('H') >= 16:
        best = max((best, mirror(word)), key=lambda p: score(word, p))
    return best


if __name__ == '__main__':
    import sys
    word = sys.argv[1]
    path = solve(word)
    print(score(word, path), path)
