"""Combine returns and diagonal contacts on a slab. See ROW_NEIGHBORS.md."""

from fractions import Fraction
from math import isqrt

import diagonal_slab as base
from fold import score
import guarded
import isolated
from overlap import passes
import raised
import retained
import seventy
import shells

PARAMS = tuple((k, p) for k in isolated.DEPTHS for p in (0, 1, 2))


def leftovers(word, k, runs):
    """Per connection, full facing column and the preceding raised site."""
    for (lo, _, t, q, e, a), (hi, p, u, v, _, _) in zip(runs, runs[1:]):
        end = lo+2*k*t-q-e+a
        if word[end] != 'H':
            continue
        assert q == e == 0 and a == 2*t-2
        full = not (v == 2*u or v % 2)
        # Even sweep, then odd. With HP into a cut, only the even sweep stays put.
        yield p, end, int(full)+int(t > 1), (1+int(t > 1) if full or hi-end > 2 else 0)


def high(option):
    """Positions outward from A and from the column beyond B."""
    if isinstance(option, raised.Double):
        return (0, 2) if option.credit == 4 else ()
    return tuple(i for i, v in zip((0, 2), option[1:]) if v is not None)


def prediction(word, k, p):
    runs, T, M, price = base.plan(word, k, p, 0)
    if not T:
        return 0
    A = sum(r[-1] for r in runs)
    D = extra = 0
    for _, _, _, f, b in raised.transitions(word, k, runs):
        D += min(len(high(f)), len(high(b)))
        extra += f[0]+b[0]
    extra += sum(f+b for _, _, f, b in leftovers(word, k, runs))
    return price+32*extra+64*D+Fraction(16*((M-2*D)**2-M*M+3*A*A), T)


def trial(word, k, runs, n, items):
    faces = base.marks(word, k, runs, n, False, shift=isolated.ready)
    bias = []
    for i, side, _, _, f, b in items:
        if f[0] != b[0]:
            bias.append((i, f[0]-b[0]))
        count = min(len(high(f)), len(high(b)))
        for parity, option in enumerate((f, b)):
            col = faces[int(side > 0)][1+parity]
            for pos in high(option)[:count]:
                j = i+pos if side == (-1)**parity else i+1-pos
                assert j not in col
                col.add(j)
    T = runs[-1][1]+runs[-1][2]
    for p, _, f, b in leftovers(word, k, runs):
        if f == b:
            continue
        if p < n:
            bias.append((2*(n-p)-1, f-b))
        if p > T-n:
            bias.append((2*(p-T+n)-1, f-b))
    return faces, bias


def choose(faces, bias, W, low, T, target):
    best = None
    for w in range(W, low-1, -1):
        for start in range(2*w):
            val = 2*sum(base.cross(face, w, start) for face in faces)
            val += sum(d if (i+start)//w % 2 == 0 else -d for i, d in bias)
            if 2*T*val >= target:
                return w, start
            if best is None or val > best[0]:
                best = val, w, start
    return best[1:]


def slab(word, k, p, log=None):
    runs, T, M, _ = base.plan(word, k, p, 0)
    n = (T-2)//2
    if n < 1:
        return [(0, 0, j) for j in range(len(word))]
    W = 1+isqrt(word.count('H')//(4*k))
    extra = list(raised.transitions(word, k, runs))
    A = sum(r[-1] for r in runs)
    D = sum(min(len(high(f)), len(high(b))) for _, _, _, f, b in extra)
    items = list(isolated.regular(extra, T, n))
    faces, bias = trial(word, k, runs, n, items)
    w, start = choose(faces, bias, W, isqrt(W), T, (M-2*D)**2+3*A*A)
    return raised.pack(word, k, runs, n, w, start, items, log=log)


def best(word):
    return max((prediction(word, k, p), k, p) for k, p in PARAMS)


def goal(word):
    groups, _, ell = retained.groups(word)
    h, g, r = word.count('H'), sum(u for _, u in groups), len(groups)
    return 4*(60*h-6*g-9*(ell+r))


def run_test(word):
    h = word.count('H')
    return bool(h) and 625*(best(word)[0]-goal(word)) >= 4*h


def covered(word):
    return run_test(word) or base.covered(word)


def direct(word):
    _, k, p = best(word)
    return slab(word, k, p)


def fast(word):
    h = word.count('H')
    if h <= 153:
        return seventy.solve(word)
    value, k, p = best(word)
    if 625*(value-goal(word)) < 4*h:
        return base.fast(word)
    path = slab(word, k, p)
    if passes(word, score(word, path), (3, 4)):
        return path
    return max((path, base.fast(word)), key=lambda s: score(word, s))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
