"""Pool 37 linear offers and the depth-four sheet. See CORE_BAND.md."""
from fractions import Fraction as Q

import borrow
import clean_cone
import flag_cycles
from fold import score, split
import lookahead
import pooled_prices as old
from pooled_prices import EPS, RATIO, passes, profile
import ports
import sheet_basis
import shells
import window_sheet


def additional(z):
    h, x, g, r = z[:4]
    y = z[7]
    two = r-y-z[301]
    yield Q(35*h+12*g-9*x, 12)
    yield Q(149*h+50*g-60*x, 50)
    yield Q(205*h+9*g-157*r, 60)
    for a, b, scale in [(9, 37, 5), (55, 216, 32)]:
        bonus = (b-a)*y+(b-2*a)*two
        yield Q((8*scale+a)*h+(3*scale-a)*g-b*r+bonus, 3*scale)


def affine(z):
    h, x, g, r, v = z[:5]
    yield from sheet_basis.offers(z[:24]+z[300:302])
    base = 5*h-Q(g, 2)-Q(3*(r+x+v), 4)
    yield 3*base/4+Q(14, 5)*(Q(51*h, 1000)-x)
    yield from additional(z)


def surplus(z):
    return max(z[0]*window_sheet.score(z), *affine(z))-Q(3, 4)*sheet_basis.upper(z)


def band(z):
    """Positive entries are necessary on a deficient period. Totals, unnormalized."""
    h, _, g, r, v = z[:5]
    y = z[7]
    return (2793707483675000*g-460858228065371*h-418829443200000*v,
            664680689*h-1087796875*g-502200000*v-365246875*y-242468750*(r-y-z[301]))


def pooled(flags):
    return old.pooled(flags, surplus)


def witness(flags):
    return old.witness(flags, surplus)


def block(word, w, t):
    candidates = (clean_cone.block(word, w, t), borrow.borrow(word),
                  lookahead.guarded(word), ports.ports(word))
    return max(candidates, key=lambda path: score(word, path))


def new_class(word):
    if word.count('H') < 512:
        return False
    return pooled([min(2, k) for k in split(word)[1]]) >= EPS


def structural(word):
    return old.linked_full.structural(word) or new_class(word)


def covered(word):
    return structural(word) or clean_cone.old.covered(word)


def fast(word):
    best = clean_cone.old.fast(word)
    if word.count('H') < 512 or passes(word, score(word, best), (3, 4)) or not structural(word):
        return best
    indices = [j for j, c in enumerate(word) if c == 'H']
    trial = flag_cycles.piece(word, indices, block)
    return max((best, trial), key=lambda path: score(word, path))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
