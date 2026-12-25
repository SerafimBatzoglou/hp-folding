"""Count only the directed transverse obstruction. See TWO_SWEEPS.md."""

from fractions import Fraction
from math import isqrt
from re import finditer

import diagonal_slab as base
from fold import score
import guarded
import inner_slab as inner
import isolated
import linked_sheet
from overlap import passes
import raised
import ripple
import row_neighbors as rows
import seventy
import shells
import vacancy

# Depth, minimum hole height for a join, four tangent coordinates in 64ths.
# Use split cuts for all six choices.
WEIGHTS = {(2, 0, 19, 2, 0, 0): 219548,
           (4, 0, 10, 0, 4, 0): 126819,
           (3, 0, 15, 0, 5, 0): 94023,
           (5, 1, 12, 1, 12, 5): 5518,
           (8, 2, 2, 1, 2, 2): 45325,
           (2, 0, 18, 2, 0, 0): 508767}
PRICE = 4332516367, 646441111, 10**9
SCALE = 65536


def decision(key, m):
    k, b, L, P, S, V = key
    penalty = 16*L*L+15*P*P+16*S*S+24*V*V
    best = (0,)*6
    for t, q, e, a, c in inner.options(k, m):
        rebate = (2*b-1)*((e >= 2*b)*(1+(t == 1))-1) if b else 0
        basic = ((10*k-3)*t+1-8*q+max(0, q-1)-11*e+max(0, 2*e-3)
                 +max(0, 2*a-1)+(q == 2*t)-(q == 0)+a+c+rebate)
        value = (SCALE*basic+512*L*(4*q-a-c)+1920*P*(a+c)
                 +2048*S*inner.holes(e, 0)+3072*V*inner.holes(e, 1)-penalty*t)
        best = max(best, (value, t, q, e, a, c))
    return best


def plan(word, key):
    runs = []
    T = M = price = 0
    for run in finditer('H+', word):
        value, t, q, e, a, c = decision(key, run.end()-run.start())
        if t:
            runs.append((run.start(), T, t, q, e, a))
            T += t
            M += 2*q-a-2*c
            price += value
    return runs, T, M, price


def cross(face, side, w, start, dz):
    q, even, odd = face
    result = 0
    for i in q | even | odd:
        row, col = divmod(i+start, w)
        a, b = (odd, even) if row % 2 else (even, odd)
        d = 2*(w-col)-1
        if dz == side:
            result -= i in a and i+d in q
        else:
            result -= i in q and i+d in b
        for u in (d, d+(-dz if row % 2 else dz)):
            if 1 < u < 2*w:
                result += (i in q and i+u in q)+(i in a and i+u in b)
    return result


def square(Q, M, A, F, U):
    """Sixteen times the quadratic numerator. M includes the marked returns."""
    H = A+(2*Q-A-M)//2
    return (max((4*Q+X-2*H)**2+3*X**2 for X in (A, A+F))+12*H**2
            +16*U[0]**2+24*sum(u*u for u in U[1:]))


def prediction(word, k, p):
    """Two-sweep prediction for the ROW_NEIGHBORS run choices in 64ths."""
    runs, T, M, price = base.plan(word, k, p, 0)
    if not T:
        return 0
    extra = list(raised.transitions(word, k, runs))
    z, A, F, U, D = inner.parts(word, k, runs, T, M, False, extra)
    Q = sum(r[3] for r in runs)
    twice = sum(f[0]+b[0] for _, _, _, f, b in extra)
    twice += sum(f+b for _, _, _, f, b in inner.leftovers(word, k, runs, False))
    joins = sum(inner.join(r[4], s[4]) for r, s in zip(runs, runs[1:]) if s[2] == 1)
    return price+32*twice+64*(D+joins)+Fraction(4*square(Q, z, A, F, U)-16*M*M, T)


def choose(faces, holes, bias, W, T, target, *, deeper=()):
    best = None
    for w in range(W, isqrt(W)-1, -1):
        for start in range(2*w):
            diff = sum(d if (i+start)//w % 2 == 0 else -d for i, d in bias)
            for dz in (-1, 1):
                val = diff+2*sum(cross(face, side, w, start, dz)
                                 for face, side in zip(faces, (-1, 1)))
                val += 2*sum(inner.cross(face, w, start, dz) for face in holes)
                val += 2*sum(ripple.hits(face, w, start, dz) for face in deeper)
                if 8*T*val >= target:
                    return w, start, dz
                if best is None or val > best[0]:
                    best = val, w, start, dz
    return best[1:]


def slab(word, key, local=False):
    k = key[0]
    returns = len(key) == 2
    h = word.count('H')
    W = 1+isqrt(h//(4*k))
    reserve = W+4+h//(2*isqrt(W)) if local else 0
    prefix = word[:max(0, len(word)-reserve)]
    runs, T, M, _ = base.plan(prefix, *key, 0) if returns else plan(prefix, key)
    n = (T-2)//2
    if n < 1:
        return [(0, 0, j) for j in range(len(word))]
    extra = []
    if returns:
        extra = list(raised.transitions(prefix, k, runs))
        items = list(isolated.regular(extra, T, n))
        faces, bias = rows.trial(prefix, k, runs, n, items)
    else:
        faces = base.marks(prefix, k, runs, n, True)
        bias = []
        for u, _, _, f, b in inner.leftovers(prefix, k, runs, True):
            if u < n:
                bias.append((2*(n-u)-1, f-b))
            elif u > T-n:
                bias.append((2*(u-T+n)-1, f-b))
    Q = sum(r[3] for r in runs)
    target = square(Q, *inner.parts(prefix, k, runs, T, M, not returns, extra)[:4])
    w, start, dz = choose(faces, inner.hole_marks(runs, n), bias, W, T, target)
    if returns:
        path = raised.pack(word, k, runs, n, w, start, items, local=local, dz=dz)
    else:
        path = ripple.pack(word, k, runs, n, w, start, local, ends=True, dz=dz)
    if local and dz == 1:
        return [(-x, -y, -z) for x, y, z in path]
    return path


def best(word):
    return max((prediction(word, k, p), (k, p)) for k, p in rows.PARAMS)


def run_test(word):
    h = word.count('H')
    return h > 0 and 625*(best(word)[0]-rows.goal(word)) >= 4*h


def sparse(word):
    h, g = inner.gap_bands.counts(word)[:2]
    return 800*g <= 123*h


def covered(word):
    return sparse(word) or run_test(word) or inner.covered(word)


def direct(word, w=None, t=None):
    return max((slab(word, key) for key in WEIGHTS), key=lambda path: score(word, path))


def block(word, w, t):
    walks = [linked_sheet.block(word, w, t)]
    walks.extend(slab(word, key, local=True) for key in WEIGHTS)
    return max(walks, key=lambda path: score(word, path))


def fast(word):
    h = word.count('H')
    if h <= 153:
        return seventy.solve(word)
    value, key = best(word)
    trial = None
    if 625*(value-rows.goal(word)) >= 4*h:
        trial = slab(word, key)
        if passes(word, score(word, trial), (3, 4)):
            return trial
    path = inner.fast(word)
    if trial is not None and score(word, trial) > score(word, path):
        path = trial
    if sparse(word) and not passes(word, score(word, path), (3, 4)):
        return vacancy.improve(word, path, direct, block)
    return path


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
