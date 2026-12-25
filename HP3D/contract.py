"""Merge strings of long gaps by temporarily treating some H's as P's."""

from math import isqrt

import lift
import rebate
from fold import score, split
from scales import join, upright


def scan(gs, reverse):
    """Unmatched longs, by the ordered greedy matching."""
    step = -1 if reverse else 1
    free = {i for i, m in enumerate(gs) if not m}
    misses = set()
    for i in (reversed(range(len(gs))) if reverse else range(len(gs))):
        if gs[i] < 2:
            continue
        if i-step in free:
            free.remove(i-step)
        elif i+step in free:
            free.remove(i+step)
        else:
            misses.add(i)
    return misses


def removals(gs):
    """Return indices of H's (starting at zero) to relabel and the original d."""
    best = set()
    for reverse in (False, True):
        misses = scan(gs, reverse)
        drop = set()
        i = 0
        while i < len(gs):
            if gs[i] < 2:
                i += 1
                continue
            j, used = i, 0
            while j < len(gs) and gs[j] >= 2:
                used += j not in misses
                j += 1
            # Leave one gap, or two if both ends are matched.
            drop.update(range(i+max(1, used), j))
            i = j
        if len(drop) > len(best):
            best = drop
    return best, len(misses)


def reduce_word(word):
    _, gs, _ = split(word)
    drop, _ = removals(gs)
    letters = list(word)
    h = 0
    for i, c in enumerate(word):
        if c == 'H':
            if h in drop:
                letters[i] = 'P'
            h += 1
    return ''.join(letters)


def floor_score(h, g, r, l, d, removed):
    """Lower bound from CONTRACT (3), without building any folds."""
    n = h-removed
    if n < 64:
        return 0
    w = isqrt(n)
    a, b, v = g-removed, d-removed, l-d
    twice_B = 2*(a+r+b+6)+v
    twice_K = 2*(min(a+2*r, 2*a-b)+8)+v
    # Put the whole expression over 8w before rounding up.
    num = w*(34*n+8*a-46*b-4*twice_K-7*twice_B+56-96*w)
    num += 24-21*(2*n+2*b+twice_B)
    return max(0, -(-num//(8*w)))


def sufficient(h, g, r, l, d, removed):
    """Compare the integer lower bound with the integer FACES upper bound."""
    upper = (20*h-8-2*g-3*(r+l))//4
    return 4*floor_score(h, g, r, l, d, removed) >= 3*upper


def clustered(h, g, r, l):
    """Simplified finite test requiring no matching."""
    left = 8*h-53*g-33*r-85*(g-l)-272
    return h >= 10000 and left >= 0 and left*left >= 352**2*h


def check_word(word):
    _, gs, _ = split(word)
    g = sum(m > 0 for m in gs)
    r = sum(m > 0 and (not i or not gs[i-1]) for i, m in enumerate(gs))
    l = sum(m >= 2 for m in gs)
    drop, d = removals(gs)
    return sufficient(word.count('H'), g, r, l, d, len(drop))


def improve(word, path):
    reduced = reduce_word(word)
    if reduced.count('H') < 64:
        return path
    other = upright(rebate.rebate(reduced))
    return max((path, other), key=lambda w: score(word, w))


def block(word, w, t):
    return improve(word, lift.block(word, w, t))


def solve(word):
    best = improve(word, lift.solve(word))
    indices = [i for i, c in enumerate(word) if c == 'H']
    a = (max(1, (len(indices)-1).bit_length())-1).bit_length()
    size = 512
    while size <= len(indices):
        w = size >> max(3, a//2)
        t = max(1, min(size >> a, w//4))
        if w >= 2*t+6:
            other = join(word, indices, size, lambda s: block(s, w, t))
            best = max((best, other), key=lambda p: score(word, p))
        size *= 2
    return best


if __name__ == '__main__':
    import sys
    word = sys.argv[1]
    path = solve(word)
    print(score(word, path), path)
