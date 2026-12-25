"""Bring an isolated inner hole to the outer side. See SURFACE_SHIFT.md."""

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
import two_sweeps as sweeps
import vacancy

# k, mode (0 off, 1 moves, 2 moves with pair credit), b, L, P, S0, S1, R
WEIGHTS = {(2, 0, 0, 20, 2, 0, 0, 0): 511443,
           (4, 1, 0, 7, 1, 0, 0, 1): 106144,
           (3, 2, 0, 14, 1, 0, 0, 4): 256764,
           (8, 0, 1, 5, 1, 3, 1, 0): 4927,
           (5, 1, 1, 12, 0, 8, 2, 0): 13107,
           (8, 0, 0, 5, 1, 3, 1, 0): 22423,
           (8, 0, 0, 4, 1, 3, 1, 0): 55776,
           (5, 1, 1, 12, 0, 9, 2, 0): 29416}
PRICE = 4404622612, 1769960708, 10**9
SCALE = 65536


def decision(key, m):
    k, mode, b, L, P, S, V, R = key
    penalty = 16*L*L+15*P*P+16*S*S+24*V*V+16*R*R
    best = (0,)*6
    for t, q, e, a, c in inner.options(k, m):
        rebate = (2*b-1)*((e >= 2*b)*(1+(t == 1))-1) if b else 0
        basic = ((10*k-3)*t+1-8*q+max(0, q-1)-11*e+max(0, 2*e-3)
                 +max(0, 2*a-1)+(q == 2*t)-(q == 0)+a+c+rebate)
        special = int(mode > 0 and (t, q, e) == (1, 2, 1))
        diff = 2*special-(2 if q == 0 else q % 2) if mode else 0
        pair = 2*special-1 if mode == 2 else 0
        value = (SCALE*(basic+diff)+(SCALE//2)*pair+512*L*(4*q-a-c)+1920*P*(a+c)
                 +2048*S*(inner.holes(e, 0)-special)+3072*V*inner.holes(e, 1)
                 +1024*R*diff-penalty*t)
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


def shifts(runs, ends):
    """Tile number -> column to deepen. First match consecutive special tiles."""
    moves = {}
    unmatched = set()
    pairs = 0
    for i, r in enumerate(runs):
        if r[2:5] != (1, 2, 1):
            continue
        if i-1 in unmatched:
            unmatched.remove(i-1)
            moves[r[1]-1] = 1
            moves[r[1]] = 0
            pairs += 1
        else:
            unmatched.add(i)
    for i in unmatched:
        if i:
            t, q = runs[i-1][2:4]
            if q == 2*t or (ends and q > 0 and q % 2 == 0):
                moves[runs[i][1]] = 0
                continue
        if i+1 < len(runs):
            t, q = runs[i+1][2:4]
            if q == 2*t or q % 2 or (ends and q > 0):
                moves[runs[i][1]] = 1
    return moves, pairs


def regular(moves, T, n):
    kept = {}
    deep = (set(), set())
    for j, d in moves.items():
        neighbor = j+2*d-1
        if max(j, neighbor) < n:
            deep[0].add(2*n-1-2*j-d)
        elif min(j, neighbor) >= T-n:
            deep[1].add(2*j+d-2*(T-n))
        else:
            continue
        kept[j] = d
    return kept, deep


def prediction(word, k, p):
    runs, T, M, _ = base.plan(word, k, p, 0)
    price = sweeps.prediction(word, k, p)
    moves, pairs = shifts(runs, False)
    D = len(moves)
    if not D:
        return price
    U = sum(inner.holes(r[4], 0) for r in runs)
    return price+64*(2*D+pairs)+Fraction(64*((U-D)**2+D*D-U*U), T)


def slab(word, key, local=False, *, join_credits=None):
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
    moves = shifts(runs, not returns)[0] if returns or key[1] else {}
    kept, deep = regular(moves, T, n)
    extra = []
    if returns:
        extra = list(raised.transitions(prefix, k, runs))
        items = list(isolated.regular(extra, T, n))
        faces, bias = rows.trial(prefix, k, runs, n, items)
    else:
        faces = base.marks(prefix, k, runs, n, True)
        bias = []
        contrasts = [(u, f-b) for u, _, _, f, b in inner.leftovers(prefix, k, runs, True)]
        if join_credits is not None:
            contrasts.extend((u, f-b) for u, f, b in join_credits(prefix, key, runs))
        for u, diff in contrasts:
            if u < n:
                bias.append((2*(n-u)-1, diff))
            elif u > T-n:
                bias.append((2*(u-T+n)-1, diff))
    Q = sum(r[3] for r in runs)
    Z, A, F, U, _ = inner.parts(prefix, k, runs, T, M, not returns, extra)
    U[0] -= len(moves)
    target = sweeps.square(Q, Z, A, F, U)+16*len(moves)**2
    remaining = [(lo, off, t, q, 0 if off in kept else e, a)
                 for lo, off, t, q, e, a in runs]
    w, start, dz = sweeps.choose(faces, inner.hole_marks(remaining, n), bias,
                                 W, T, target, deeper=deep)
    if returns:
        path = raised.pack(word, k, runs, n, w, start, items, local=local, dz=dz, shifts=kept)
    else:
        path = ripple.pack(word, k, runs, n, w, start, local, ends=True, dz=dz, shifts=kept)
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
    return 5000*g <= 773*h


def covered(word):
    return sparse(word) or run_test(word) or sweeps.covered(word)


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
    path = sweeps.fast(word)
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
