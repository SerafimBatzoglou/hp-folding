"""Score the outer ladders and combine whole-chain slab estimates. See RUNGS.md."""

from fractions import Fraction as F
from itertools import product

import contour
from fold import diff, score, split, STEPS
import guarded
import inner_slab as inner
from overlap import passes
import shells
import surface_shift as slab
import triple_rate as previous
import two_sweeps
import vacancy

CAP = 256
KEY = (2, 0, 0, 20, 2, 0, 0, 0)


def brackets(word):
    """Groups of >=3 positive gaps, first and last of length one."""
    gaps = split(word)[1]
    count = start = 0
    for end, gap in enumerate(gaps+[0]):
        if not gap:
            if end-start >= 3 and gaps[start] == gaps[end-1] == 1:
                count += 1
            start = end+1
    return count


def rung(text, a, b, direction):
    """Contacts involving an interior H other than a possible first unused H."""
    left, right = (0, a, 0), (direction, b, 0)
    path = [left]+contour.route(left, right, len(text)-2)+[right]
    protected = int(diff(left, right) in STEPS)
    if text[1] == 'H' and len(text) > 3:
        protected += diff(path[1], right) in STEPS
    return min(CAP, score(text, path)-protected)


def credits(word, key, runs):
    """Tile offset and credits for even/odd rows. Minimize over admissible shifts."""
    k, mode = key[:2]
    for left, right in zip(runs, runs[1:]):
        lo, _, t, q, e, a = left
        hi, offset, _, v, _, _ = right
        i = lo+2*k*t-q-e+a-1
        if word.find('H', i+2, hi) == -1:
            continue
        u = bool(q and q % 2 == 0)
        v = bool(v)
        can = mode and u and v
        A = (k-u, k-2) if can and left[2:5] == (1, 2, 1) else (k-u,)
        B = (k-v, k-2) if can and right[2:5] == (1, 2, 1) else (k-v,)
        text = word[i:hi+1]
        yield (offset, *(min(rung(text, x, y, d) for x, y in product(A, B))
                         for d in (1, -1)))


def prediction(word, key):
    """In contacts, before boundary losses. No returns on the eight plans."""
    runs, T, M, _ = slab.plan(word, key)
    if not T:
        return F(0)
    k, mode = key[:2]
    Q = sum(r[3] for r in runs)
    _, A, flips, U, _ = inner.parts(word, k, runs, T, M, True, ())
    C = (2*Q-A-M)//2
    moves, pairs = slab.shifts(runs, True) if mode else ({}, 0)
    D = len(moves)
    U[0] -= D
    square = two_sweeps.square(Q, M, A, flips, U)+16*D*D
    total = F(square, 16*T)+A+C+2*D+pairs
    for _, _, t, q, e, a in runs:
        total += ((10*k-3)*t+1-8*q+max(0, q-1)-11*e+max(0, 2*e-3)
                  +max(0, 2*a-1)+(q == 2*t)-(q == 0))
    for left, right in zip(runs, runs[1:]):
        total += (not left[3] or left[3] % 2 == 1) and not right[3]
        if right[2] == 1:
            total += inner.join(left[4], right[4])
    twice = sum(f+b for _, _, _, f, b in inner.leftovers(word, k, runs, True))
    twice += sum(f+b for _, f, b in credits(word, key, runs))
    return total+F(twice, 2)


def best(word):
    return max((prediction(word, key), key) for key in slab.WEIGHTS)


def test(h, g, r, ell, count, value):
    a, b, scale = slab.PRICE
    base = F(a*(h-g)-b*r, scale)
    bonus = max(F(slab.WEIGHTS[KEY]*count, 10**6), value-base)
    return h > 0 and (5000*g <= 773*h+860*bonus or
                      100000*value >= 18750*(20*h-2*g-3*(r+ell))+h)


def new_class(word):
    return test(*previous.counts(word)[:4], brackets(word), best(word)[0])


def covered(word):
    return new_class(word) or previous.covered(word)


def direct(word, w=None, t=None):
    return max((slab.slab(word, key, join_credits=credits) for key in slab.WEIGHTS),
               key=lambda path: score(word, path))


def block(word, w, t):
    walks = [slab.linked_sheet.block(word, w, t)]
    walks.extend(slab.slab(word, key, True, join_credits=credits) for key in slab.WEIGHTS)
    return max(walks, key=lambda path: score(word, path))


def fast(word):
    if word.count('H') <= 153:
        return previous.fast(word)
    value, key = best(word)
    if not test(*previous.counts(word)[:4], brackets(word), value):
        return previous.fast(word)
    trial = slab.slab(word, key, join_credits=credits)
    if passes(word, score(word, trial), (3, 4)):
        return trial
    path = max((trial, previous.fast(word)), key=lambda p: score(word, p))
    if passes(word, score(word, path), (3, 4)):
        return path
    return vacancy.improve(word, path, direct, block)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
