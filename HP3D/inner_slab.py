"""Credit edges between holes in partial FCC tiles. See INNER_SLAB.md."""

from fractions import Fraction
from math import isqrt
from re import finditer

import diagonal_slab as base
from fold import score
import gap_bands
import guarded
import isolated
import linked_sheet
from overlap import passes
import raised
import ripple
import row_neighbors as rows
import seventy
import shells
import vacancy

# Depth, split cuts, join price, then four tangent coordinates in 64ths.
WEIGHTS = {(5, 1, 1, 11, 1, 12, 5): 33362,
           (3, 1, 0, 15, 0, 5, 0): 151573,
           (4, 1, 0, 10, 0, 4, 0): 75329,
           (8, 0, 0, 1, 1, 2, 2): 53043,
           (2, 1, 0, 18, 2, 0, 0): 337639,
           (2, 1, 0, 18, 3, 0, 0): 349054}
PRICE = 4345140905, 880980287, 10**9
SCALE = 16384


def holes(e, j):
    return min(2, max(0, e-2*j))


def options(k, m):
    if m < 2:
        return
    t, r = divmod(m, 2*k)
    if t:
        a = min(r, 2*t-2)
        yield t, 0, 0, a, int(a < r)
    if r:
        t += 1
        d = 2*k-r
        for q in (0, min(2*t, d)):
            e = d-q
            if not e or max(2, e) <= k-bool(q):
                yield t, q, e, 0, 0


def decision(key, m):
    k, ends, b, L, P, S, V = key
    penalty = 4*L*L+3*P*P+4*S*S+6*V*V
    best = (0,)*6
    for t, q, e, a, c in options(k, m):
        base_price = ((10*k-3)*t+1-8*q+max(0, q-1)-11*e+max(0, 2*e-3)
                      +max(0, 2*a-1)+ends*((q == 2*t)-(q == 0))+a+c
                      +b*((e >= 2)+(e >= 2 and t == 1)-1))
        price = (SCALE*base_price+256*L*(2*q-a-c)+384*P*(a+c)
                 +512*S*holes(e, 0)+768*V*holes(e, 1)-penalty*t)
        best = max(best, (price, t, q, e, a, c))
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


def hole_marks(runs, n):
    """For each face, depth and parity, mark columns with an inner hole."""
    T = runs[-1][1]+runs[-1][2]
    levels = (max(r[4] for r in runs)+1)//2
    faces = [[(set(), set()) for _ in range(levels)] for _ in range(2)]
    for _, off, t, _, e, _ in runs:
        tile = off+t-1
        if n <= tile < T-n:
            continue
        side = int(tile >= T-n)
        for j in range((e+1)//2):
            for parity in (0, 1):
                for d in range(holes(e, j)):
                    i = 2*tile+(d ^ parity)
                    faces[side][j][parity].add(i-2*(T-n) if side else 2*n-1-i)
    return faces


def cross(face, w, start, dz=-1):
    """Equal-level hole pairs and their additional y-z diagonals."""
    result = 0
    for j, (even, odd) in enumerate(face):
        for i in even | odd:
            row, col = divmod(i+start, w)
            a, b = (odd, even) if row % 2 else (even, odd)
            if i not in a:
                continue
            d = 2*(w-col)-1
            if d > 1 and i+d in b:
                result += 1+(j > 0)
            skew = d+(-dz if row % 2 else dz)
            if 1 < skew < 2*w and i+skew in b:
                result += 1
    return result


def join(e, f):
    """Minimum across row parities at a join with holes in the facing tiles."""
    x, y = e//2, (f+1)//2
    even = min(x, y)+min(max(0, x-1), y)
    x, y = (e+1)//2, f//2
    odd = min(x, y)+min(x, max(0, y-1))
    return min(even, odd)


def leftovers(word, k, runs, ends):
    for (lo, _, t, q, e, a), (hi, p, u, v, _, _) in zip(runs, runs[1:]):
        end = lo+2*k*t-q-e+a
        if word[end] == 'H':
            assert q == e == 0 and a == 2*t-2
            cut = bool(v) if ends else bool(v == 2*u or v % 2)
            flip = cut and hi-end == 2
            yield p, end, flip, int(not cut)+int(t > 1), (0 if flip else 1+int(t > 1))


def parts(word, k, runs, T, M, ends, extra):
    A = sum(r[-1] for r in runs)
    D = sum(min(len(rows.high(f)), len(rows.high(b))) for _, _, _, f, b in extra)
    F = sum(flip for _, _, flip, _, _ in leftovers(word, k, runs, ends))
    U = [sum(holes(r[4], j) for r in runs) for j in range((k+1)//2)]
    return M-2*D, A, F, U, D


def square(M, A, F, U):
    return (max((M+f)**2+3*(A+f)**2 for f in (0, F))
            +4*U[0]**2+6*sum(v*v for v in U[1:]))


def prediction(word, k, p):
    """Enriched ROW_NEIGHBORS prediction, still measured in 64ths."""
    runs, T, M, price = base.plan(word, k, p, 0)
    if not T:
        return 0
    extra = list(raised.transitions(word, k, runs))
    z, A, F, U, D = parts(word, k, runs, T, M, False, extra)
    twice = sum(f[0]+b[0] for _, _, _, f, b in extra)
    twice += sum(f+b for _, _, _, f, b in leftovers(word, k, runs, False))
    rebate = sum(join(r[4], s[4]) for r, s in zip(runs, runs[1:]) if s[2] == 1)
    return price+32*twice+64*(D+rebate)+Fraction(16*(square(z, A, F, U)-M*M), T)


def choose(faces, inner, bias, W, T, target):
    best = None
    for w in range(W, isqrt(W)-1, -1):
        for start in range(2*w):
            val = 2*sum(base.cross(face, w, start) for face in faces)
            val += 2*sum(cross(face, w, start) for face in inner)
            val += sum(d if (i+start)//w % 2 == 0 else -d for i, d in bias)
            if 2*T*val >= target:
                return w, start
            if best is None or val > best[0]:
                best = val, w, start
    return best[1:]


def slab(word, key, local=False):
    """A two-element key selects ROW_NEIGHBORS with returns, others use WEIGHTS."""
    k = key[0]
    returns = len(key) == 2
    ends = False if returns else key[1]
    h = word.count('H')
    W = 1+isqrt(h//(4*k))
    reserve = W+4+h//(2*isqrt(W)) if local else 0
    prefix = word[:max(0, len(word)-reserve)]
    if returns:
        runs, T, M, _ = base.plan(prefix, *key, 0)
    else:
        runs, T, M, _ = plan(prefix, key)
    n = (T-2)//2
    if n < 1:
        return [(0, 0, j) for j in range(len(word))]
    extra = []
    if returns:
        extra = list(raised.transitions(prefix, k, runs))
        items = list(isolated.regular(extra, T, n))
        faces, bias = rows.trial(prefix, k, runs, n, items)
    else:
        faces = base.marks(prefix, k, runs, n, ends)
        bias = []
        for u, _, _, f, b in leftovers(prefix, k, runs, ends):
            if u < n:
                bias.append((2*(n-u)-1, f-b))
            elif u > T-n:
                bias.append((2*(u-T+n)-1, f-b))
    target = square(*parts(prefix, k, runs, T, M, ends, extra)[:4])
    w, start = choose(faces, hole_marks(runs, n), bias, W, T, target)
    if returns:
        return raised.pack(word, k, runs, n, w, start, items, local=local)
    return ripple.pack(word, k, runs, n, w, start, local, ends=ends)


def best(word):
    return max((prediction(word, k, p), (k, p)) for k, p in rows.PARAMS)


def run_test(word):
    h = word.count('H')
    return h > 0 and 625*(best(word)[0]-rows.goal(word)) >= 4*h


def sparse(word):
    h, g = gap_bands.counts(word)[:2]
    return 20000*g <= 3071*h


def covered(word):
    return sparse(word) or run_test(word) or gap_bands.covered(word)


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
    path = gap_bands.fast(word)
    if trial is not None and score(word, trial) > score(word, path):
        path = trial
    if sparse(word) and not passes(word, score(word, path), (3, 4)):
        return vacancy.improve(word, path, direct, block)
    return path


def solve(word):
    """The bounded-H fallback in the all-length theorem can be very expensive."""
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
