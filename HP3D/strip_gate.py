"""A sufficient binary strip test and the combined FCC folding algorithm."""

import flag_cycles as previous
from fold import score, split
import guarded
from overlap import passes
import ports
import retained
import shells

PRICES = ((760, 150, 150), (732, 98, 98), (721, 61, 142))
TILES = ((0, 0), (0, 3, 72, 81, 11, 1, 2, 0),
         (19, 524, 405, 272, 0, 0, 61, 3, 0, 0))


def price(m, g, r):
    return max(a*m-b*g-c*r for a, b, c in PRICES)


def rate(flags):
    """Relaxed score for at least three H's in one orientation."""
    positions = [0]
    for bit in flags:
        positions.append(positions[-1]+1+bit)
    if len(positions) < 3:
        return 0
    layer = retained.layer(positions, retained.starts(positions), 0, None)
    return layer[0][0][0]-2


def deficit(flags):
    g = sum(flags)
    r = sum(v and (i == 0 or not flags[i-1]) for i, v in enumerate(flags))
    goal = price(len(flags)+1, g, r)
    left = goal-200*rate(flags)
    if left <= 0:
        return 0
    return max(0, min(left, goal-200*rate(flags[::-1])))


def accepted(flags, size, cost=deficit):
    """Test one dyadic size, with the same H ranks as scales.join."""
    h = len(flags)+1
    m = size-2-2*ports.GUARD
    budget = (h//size)*120000+200*h//h.bit_length()
    for start in range(0, h-size+1, size):
        a = start+ports.GUARD
        budget -= cost(flags[a:a+m-1])
        if budget < 0:
            return False
    return True


def qualifies(flags, cost=deficit):
    h = len(flags)+1
    exponents = range(9, h.bit_length())
    needed = (len(exponents)+1)//2
    for i, j in enumerate(exponents):
        if accepted(flags, 1 << j, cost):
            needed -= 1
            if not needed:
                return True
        if i+1+needed > len(exponents):
            return False
    return needed == 0


def new_class(word):
    return 'H' in word and qualifies([int(g > 0) for g in split(word)[1]])


def covered(word):
    return previous.covered(word) or new_class(word)


def fast(word):
    h = word.count('H')
    if h >= 273:
        trial = retained.direct(word)
        if passes(word, score(word, trial), (3, 4)):
            return trial
    path = previous.fast(word)
    if h < 512 or passes(word, score(word, path), (3, 4)):
        return path
    indices = [i for i, a in enumerate(word) if a == 'H']
    candidate = previous.piece(word, indices)
    return max((path, candidate), key=lambda walk: score(word, walk))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
