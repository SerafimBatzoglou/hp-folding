"""Pool the sheet and the affine offers on selected dyadic scales. See POOLED_PRICES.md."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import isqrt

import clean_cone
from clean_cone import RATIO, upper, passes
from fold import score, split
import linked_full
import sheet_basis
import shells
import window_sheet as sheet

EPS = Q(1, 100000)


def arrows(period):
    """The period ends in a single. Build each matching separately."""
    rows = [[c, 0, 0] for c in period]
    for p, step in enumerate((1, -1), 1):
        order = range(len(rows))[::step]
        for i in order:
            if rows[i][0] != 2:
                continue
            for j in (i-step, i+step):
                if 0 <= j < len(rows) and not rows[j][0] and not rows[j][p]:
                    rows[i][p], rows[j][p] = j-i, i-j
                    break
    return tuple(map(tuple, rows))


@cache
def active(path):
    """Nonzero mask indices for each admissible seven-letter window."""
    return tuple(i for i, x in enumerate(sheet.raw(path)) if x)


def profile(period):
    if not period or period[-1] != 1:
        raise ValueError('Need a period ending in a single')
    seq = arrows(period)
    pad = (seq*6)[-6:]+seq
    z = [0]*sheet.SIZE
    lengths = []
    for path, count in Counter(pad[i:i+7] for i in range(len(seq))).items():
        for j in active(path):
            z[j] += count
        p = tuple(int(bool(v[0])) for v in path)
        z[5] += count*all(p[-3:])
        z[6] += count*all(p[-4:])
        z[23] += count*(p[-5:] == (1, 1, 0, 1, 1))
        z[300] += count*(p[-5:] == (1, 1, 1, 1, 0))
    run = 0
    for c, a, _ in seq:
        if not c:
            run += 1
            continue
        z[1] += int(c == 2 and not a)
        z[2] += 1
        z[4] += int(c == 2 and bool(a))
        if run:
            lengths.append(run)
            run = 0
    z[0] = len(seq)
    z[3] = len(lengths)
    z[7] = lengths.count(1)
    z[8] = sum(b == 1 and lengths[i-1] > 1 for i, b in enumerate(lengths))
    z[301] = sum(b >= 3 for b in lengths)
    for p in range(2):
        def m(i):
            return z[sheet.col(p, i)]
        j = 9+7*p
        z[j:j+7] = m(2), m(37), m(1)-m(3), m(7), m(105), m(101), m(40)
    return z


def surplus(z):
    """Unnormalized best of the 33 offers less 3/4 of the signed price."""
    h, x, g, r, v = z[:5]
    u0 = 5*h-Q(g, 2)-Q(3*(r+x+v), 4)
    release = 3*u0/4+Q(14, 5)*(Q(51*h, 1000)-x)
    best = max(h*sheet.score(z), release, *sheet_basis.offers(z[:24]+z[300:302]))
    return best-3*sheet_basis.upper(z)/4


def levels(flags, price=surplus):
    """Return the mean surplus per retained H at each full-block size."""
    h = len(flags)+1
    for j in range(9, h.bit_length()):
        size = 1 << j
        values = (price(profile(tuple(flags[i:i+size-3])+(1,)))
                  for i in range(0, h-size+1, size))
        yield size, sum(values)/((size-2)*(h//size))


def pooled(flags, price=surplus):
    rates = sorted((a for _, a in levels(flags, price)), reverse=True)
    if not rates:
        return None
    k = 1+isqrt(len(rates)-1)
    return sum(rates[:k])/k


def witness(flags, price=surplus):
    """Return an exact counterexample to the comparison if the pooled test fails."""
    if len(flags) < 511 or pooled(flags, price) >= EPS:
        return None
    h = len(flags)+1
    for size, rate in levels(flags, price):
        if rate >= EPS:
            continue
        for i in range(0, h-size+1, size):
            period = tuple(flags[i:i+size-3])+(1,)
            value = price(profile(period))/len(period)
            if value < EPS:
                return period, value
    raise AssertionError('A deficient average must contain a deficient core')


def new_class(word):
    if word.count('H') < 512:
        return False
    return pooled([min(2, g) for g in split(word)[1]]) >= EPS


def structural(word):
    return linked_full.structural(word) or new_class(word)


def covered(word):
    return structural(word) or clean_cone.old.covered(word)


def fast(word):
    return clean_cone.compete(word, structural)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
