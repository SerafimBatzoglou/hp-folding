"""Count HH contacts on the short path when a longer return does not fit."""

from functools import partial
from re import finditer

import flag_cycles
from fold import score
from halo import allowance
from nested_routes import face
import route_gain as old
from route_gain import RATIO, passes, upper
from shelf import stats
import shells
import sliding_rows as rows
import three_routes


def describe(word, side, z, tiles):
    row = three_routes.describe(word, side, z, tiles)
    row.doubles = [row.requests[b.start] for a, b in zip(tiles, tiles[1:])
                   if 'HH' in word[a.end:b.start]]
    return row


def partition(word, side, w, s, limit=0):
    return rows.partition(word, side, w, s, limit, planner=three_routes.prism.layout,
                          describe_row=describe)


def bonus(row, z, side, offset, s, ask):
    """Sum the extra contact counts times s^7, conditional on the source."""
    total = 0
    for x, d, _, k in row.doubles:
        u = offset+x
        if d == 1:
            total += ask(z+side, u-side, 3)*s**6
            continue
        before = ask(z-side, u)+ask(z-side, u, 3)
        if k <= 3:
            total += before*s**6
            continue
        missed = s-ask(z-2*side, u)
        route = 0
        if k >= 13:
            route = 1
            for i in range(1, 6):
                route *= ask(z+i*side, u)
        total += before*missed*(s**5-route)
    return total


choose = partial(three_routes.choose, nested=True, supplement=bonus)


def local(word, w, s):
    return rows.place(word, w, s, 0, partition, choose, face)


def block(word, w, s):
    return max((old.block(word, w, s), local(word, w, s)), key=lambda p: score(word, p))


def streaks(word):
    last = False
    count = 0
    for run in finditer('HH+', word):
        size_two = run.end()-run.start() == 2
        count += size_two and not last
        last = size_two
    return count


# p, alpha, beta in millionths. rho = 3/16.
LINES = ((4531020, 4096490, 250000), (4532930, 4122670, 489600),
         (4534690, 4146740, 706000))


def new_class(word):
    h, g, r, ell = stats(word)
    f = streaks(word)
    bound = 20*h-2*g-3*(r+ell)-allowance(g, r, ell)
    return bool(h and any((p-1)*h-alpha*(g+r)+beta*f >= 187500*(r+bound)
                          for p, alpha, beta in LINES))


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
