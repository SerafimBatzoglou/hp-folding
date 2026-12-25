"""Couple the slab fold with its actual return space. See AVAILABILITY.md."""
from re import finditer

import flag_cycles
from fold import score
from halo import allowance
import positive_returns as old
from positive_returns import RATIO, block, passes, stats, streaks, upper
import shells

# p, alpha, rho, mu, beta in units of 1/100000.
LINES = (
    (443850, 413500, 200000, 0, 0),
    (454319, 408300, -32500, 0, 0),
    (453677, 408500, -18750, 0, 0),
    (445770, 413500, 162000, 0, 0),
    (464303, 410460, -7150, 800000, 11590),
    (461291, 409840, -13230, 540000, 29180),
    (456404, 410470, -27970, 94190, 72230),
    (455045, 409010, -33520, 28480, 84910),
    (454289, 407880, -34470, 0, 83750),
    (454279, 407820, -34570, 0, 83940),
    (456718, 410680, -25580, 118960, 69930),
)


def estimates(word):
    h, g, r, ell = stats(word)
    t = sum(1 for _ in finditer('HHH+', word))
    f = streaks(word)
    target = 187500*(20*h-2*g-3*(r+ell)-allowance(g, r, ell))
    return [10*(p*h-alpha*(g+r)+rho*r-mu*t+beta*f)-h-target
            for p, alpha, rho, mu, beta in LINES]


def new_class(word):
    return 'H' in word and max(estimates(word)) >= 0


def covered(word):
    return new_class(word) or old.covered(word)


def fast(word):
    path = old.fast(word)
    if word.count('H') < 512 or passes(word, score(word, path), (3, 4)) or not new_class(word):
        return path
    ids = [i for i, a in enumerate(word) if a == 'H']
    trial = flag_cycles.piece(word, ids, block)
    return max((path, trial), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
