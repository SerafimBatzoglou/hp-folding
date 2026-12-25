
"""Route a pair of isolated H's around raised slab columns. See RAISED.md."""

from re import finditer
from typing import NamedTuple

from fold import score
import guarded
import isolated
from overlap import passes
import retained
import ripple
import seventy
import shells
import spaced


class Double(NamedTuple):
    credit: int


def transitions(word, k, runs):
    old = {p: (lo, hi, f, b) for p, lo, hi, f, b in isolated.transitions(word, k, runs)}
    for (i, _, t, q, e, a), (j, p, u, v, holes, r) in zip(runs, runs[1:]):
        if min(t, u) < 2 or q or v:
            continue
        lo = i+2*k*t-e+a
        end = j+2*k*u-holes+r
        if (j-lo < 6 or word[lo:lo+2] != 'PH' or word[j-2:j] != 'HP'
                or (end < len(word) and word[end] == 'H')):
            continue
        high_left = not isolated.ready(t, q, a) and a >= 2*t-3
        high_right = not isolated.ready(u, v, r) and r > 0
        mode = Double(4-high_left-high_right)
        if p in old:
            assert max(old[p][2][0], old[p][3][0]) <= mode.credit
        old[p] = (lo, j, mode, mode)
    for p, (lo, hi, f, b) in old.items():
        yield p, lo, hi, f, b


def route(m, high_a, high_b):
    """Two outer P's, two selected H's, m middle letters."""
    left = [(0, 1), (-1, 2)] if high_a else [(-1, 1), (0, 1)]
    right = [(1, 2), (1, 1)] if high_b else [(2, 1), (1, 1)]
    if not high_b:
        middle = isolated.ladder(0, m)
    elif high_a:
        middle = [(x, y+1) for x, y in isolated.ladder(-1, m)]
    elif m == 2:
        middle = [(0, 2), (0, 3)]
    else:
        middle = [(0, 2)]+[(x, y+1) for x, y in isolated.ladder(0, m-1)]
    return left+middle+right


def pack(word, k, runs, n, w, start, items, local=False, log=None, *, dz=-1, shifts=None):
    single = [t for t in items if not isinstance(t[4], Double)]
    path = isolated.pack(word, k, runs, n, w, start, single, local, dz=dz, shifts=shifts)
    occupied = set(path)
    for i, side, lo, hi, f, b in items:
        if not isinstance(f, Double):
            continue
        row, col = divmod(i+start, w)
        if col < 2 or col+3 >= w:
            continue
        odd = row % 2
        a, d = path[lo-1], path[hi]
        if odd:
            a, d = d, a
        x, y, z = a
        assert d == (x+side, y, z) and y == (k if side > 0 else 1-k) and z == dz*row
        high_a = (x-side, y+side, z) in occupied
        high_b = (x+2*side, y+side, z) in occupied
        assert 4-high_a-high_b >= f.credit
        patch = route(hi-lo-4, high_a, high_b)
        assert len(patch) == hi-lo
        new = [(x+side*j, y+side*v, z) for j, v in patch]
        path[lo:hi] = new[::-1] if odd else new
        if log is not None:
            log.append((lo, hi, odd, side, high_a, high_b, f.credit))
    return path


def slab(word, k, local=False, log=None):
    return isolated.slab(word, k, local, log, moves=transitions, assemble=pack)


def price(word, k):
    runs = list(ripple.plans(word, k))
    base = sum(ripple.decision(k, m.end()-m.start())[0] for m in finditer('H+', word))
    return base+8*sum(f[0]+b[0] for _, _, _, f, b in transitions(word, k, runs))


def comparison(word):
    runs, _, ell = retained.groups(word)
    h, g, r = word.count('H'), sum(u for _, u in runs), len(runs)
    target = 60*h-6*g-9*(ell+r)
    for k in isolated.DEPTHS:
        yield price(word, k)-target


def new_class(word):
    h = word.count('H')
    return h > 0 and 625*max(comparison(word)) >= h


def direct(word):
    return max((slab(word, k) for k in isolated.DEPTHS), key=lambda p: score(word, p))


def fast(word):
    # The h <= 153 shortcut in shells.passes assumes this candidate.
    if word.count('H') <= 153:
        return seventy.solve(word)
    trial = None
    if new_class(word):
        trial = direct(word)
        if passes(word, score(word, trial), (3, 4)):
            return trial
    best = spaced.fast(word)
    return trial if trial is not None and score(word, trial) > score(word, best) else best


def covered(word):
    return new_class(word) or spaced.covered(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, guarded.RATIO):
        return path
    return shells.exact(word)
