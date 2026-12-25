
"""Use free space at internal slab joins to recover H's from the connecting path."""

from math import isqrt
from re import finditer

from fold import score
import guarded
from overlap import passes
import retained
import ripple
import seventy
import shells
import spaced

DEPTHS = tuple(range(2, 17))


def ready(t, q, r):
    return q == 0 and t >= 3+(r+1)//2


def pattern(s, left, right, low_a, low_b):
    """Signed local x increases from A to B. Return credit and the two selected indices."""
    i = s.find('H')
    if i < 0:
        return 0, None, None
    j = len(s)-2
    last = right and s[j] == 'H'
    if left:
        if last and j-i >= 3:
            return 4, i, j
        return 2-low_b, i, None
    if last and j >= 3+low_a:
        return 2, None, j
    return 0, None, None


def transitions(word, k, runs):
    """A connection after tile p-1. Each end run must use its entire H run."""
    prev = None
    for start, off, t, q, e, r in runs:
        end = start+2*k*t-q-e+r
        if end < len(word) and word[end] == 'H':
            prev = None
            continue
        free = ready(t, q, r)
        if prev is not None and (prev[1] or free):
            lo, other, short = prev
            data = word[lo:start]
            low = int(q == 2*t or q % 2)
            f = pattern(data, other, free, short, low)
            b = pattern(data[::-1], free, other, low, short)
            if f[0] or b[0]:
                yield off, lo, start, f, b
        prev = end, free, int(q == 2*t)


def price(word, k):
    """Sixteenths, before boundary loss."""
    runs = list(ripple.plans(word, k))
    base = sum(ripple.decision(k, m.end()-m.start())[0] for m in finditer('H+', word))
    return base+8*sum(f[0]+b[0] for _, _, _, f, b in transitions(word, k, runs))


def ladder(x, m):
    """From (x,2) to (x+1,2) with exactly m sites, m >= 2."""
    assert m >= 2
    return ([(x, 2+i) for i in range((m+1)//2)]
            + [(x+1, 2+i) for i in reversed(range(m//2))])


def route(m, i, j, low_a, low_b):
    if i is None:
        left = [(0, 0)]*low_a+[(0, 1)]+ladder(0, j-1-low_a)
    else:
        left = [(-1, 1)]
        if i > 1:
            left += [(-1, 2)] if i == 2 else ladder(-2, i-1)
        left.append((0, 1))
        if j is None:
            right = [(1, 0)]*low_b
            b = m-i-1-low_b
            if b:
                right = [(1, 1)]+right
            if b > 1:
                left += [(0, 2)] if b == 2 else ladder(0, b-1)
            return left+right
        left += ladder(0, j-i-1)
    return left+[(2, 1), (1, 1)]


def regular(options, total, n):
    """Index of the left central column in footprint order, and face sign."""
    for p, lo, hi, f, b in options:
        if p+2 <= n and p >= 2:
            yield 2*(n-p)-1, -1, lo, hi, f, b
        elif p-2 >= total-n and p+2 <= total:
            yield 2*(p-(total-n))-1, 1, lo, hi, f, b


def choose(n, faces, W, least, items):
    """Match the joint average over widths and offsets, before suppressing turns."""
    q = sum(map(len, faces))
    den = W*(W+1)*(2*n+2*W-1)
    num = W**2*q*q-(3*q*W+2*q*least*(least-1))*(2*n+2*W-1)
    diff = [(i, f[0]-b[0]) for i, _, _, _, f, b in items if f[0] != b[0]]
    for w in range(W, least-1, -1):
        for start in range(2*w):
            value = 2*sum(ripple.hits(face, w, start) for face in faces)
            value += sum(-v if (i+start)//w % 2 else v for i, v in diff)
            if den*value >= 2*num:
                return w, start
    raise AssertionError('No width attains the average')


def pack(word, k, runs, n, w, start, items, local=False, log=None, *, dz=-1, shifts=None):
    path = ripple.pack(word, k, runs, n, w, start, local, clear=True, dz=dz, shifts=shifts)
    for i, side, lo, hi, f, b in items:
        row, col = divmod(i+start, w)
        if col < 2 or col+3 >= w:
            continue
        odd = row % 2
        credit, first, last = b if odd else f
        if not credit:
            continue
        a, d = path[lo-1], path[hi]
        if odd:
            a, d = d, a
        y = k if side > 0 else 1-k
        assert d[0] == a[0]+side and d[2] == a[2] == dz*row
        low_a, low_b = side*(y-a[1]), side*(y-d[1])
        patch = route(hi-lo, first, last, low_a, low_b)
        assert len(patch) == hi-lo
        new = [(a[0]+side*x, y+side*v, a[2]) for x, v in patch]
        path[lo:hi] = new[::-1] if odd else new
        if log is not None:
            log.append((lo, hi, side, odd, credit, first, last))
    return path


def slab(word, k, local=False, log=None, *, moves=transitions, assemble=pack):
    if k < 2:
        raise ValueError('Need depth at least two')
    h = word.count('H')
    W = 1+isqrt(h//(4*k))
    least = isqrt(W)
    cut = W+4+h//(2*least) if local else 0
    prefix = word[:max(0, len(word)-cut)]
    runs = list(ripple.plans(prefix, k))
    total = sum(t for _, _, t, *_ in runs)
    n = (total-2)//2
    if n < 1:
        return [(0, 0, j) for j in range(len(word))]
    items = list(regular(moves(prefix, k, runs), total, n))
    w, start = choose(n, ripple.missing(runs, n), W, least, items)
    return assemble(word, k, runs, n, w, start, items, local, log)


def comparison(word):
    """At each depth yield 16 times the predicted surplus over 3 U0 / 4."""
    runs, _, ell = retained.groups(word)
    h, g, r = word.count('H'), sum(u for _, u in runs), len(runs)
    target = 60*h-6*g-9*(ell+r)
    for k in DEPTHS:
        yield price(word, k)-target


def new_class(word):
    h = word.count('H')
    return h > 0 and 625*max(comparison(word)) >= h


def direct(word):
    return max((slab(word, k) for k in DEPTHS), key=lambda p: score(word, p))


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
