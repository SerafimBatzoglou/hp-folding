"""Use opposite signs for raised and shortened columns. See SIGNED_ROWS.md."""

from fractions import Fraction
from math import isqrt

from fold import score
import guarded
import isolated
import linked_sheet
from overlap import passes
import raised
import retained
import ripple
import seventy
import shells
import spaced
import vacancy

# Each entry gives eight times the tangent point, the endpoint coefficient and weight.
WEIGHTS = {2: (2, 1, 64466), 3: (2, 1, 20568), 4: (1, 1, 7430),
           5: (1, 1, 2790), 6: (1, 1, 1030), 8: (0, 0, 3716)}
PRICE = (43554725, 11724638, 10000000)


def fixed_rises(a):
    # With a lone rise, the first and last joins may have different signs.
    return a if a % 2 == 0 else max(0, a-2)


def totals(runs, k):
    tiles = short = fixed = extra = 0
    previous = None
    for _, _, t, q, e, a in runs:
        tiles += t
        short += q
        fixed += fixed_rises(a)
        first = bool(q == 2*t or q % 2)
        if previous is not None:
            extra += (not previous and not first) if k <= 3 else (previous and first)
        previous = q == 2*t
    # Choose between marking every fixed rise and none of them.
    if fixed*tiles+(short-fixed)**2 < short**2:
        fixed = 0
    return tiles, short, fixed, extra


def price(word, k):
    """Sixteenths, including the exact square before boundary losses."""
    t, q, a, extra = totals(ripple.plans(word, k), k)
    if not t:
        return Fraction(0)
    return raised.price(word, k)+16*extra+8*a+Fraction((4*(q-a)-t)**2, t)


def marks(runs, n, use_rises):
    faces = tuple({i: -1 for i in f} for f in ripple.missing(runs, n))
    if not use_rises:
        return faces
    total = runs[-1][1]+runs[-1][2]
    for _, offset, t, q, _, a in runs:
        start = 2*offset+1+2*isolated.ready(t, q, a)+a % 2
        for j in range(start, start+fixed_rises(a)):
            if j < 2*n:
                faces[0][2*n-1-j] = 1
            elif j >= 2*(total-n):
                faces[1][j-2*(total-n)] = 1
    return faces


def signed(face, w, start):
    result = 0
    for i, sign in face.items():
        row, col = divmod(i+start, w)
        d = 2*(w-col)-1
        if d > 1:
            result += sign*face.get(i+d, 0)
        skew = d+(1 if row % 2 else -1)
        if 1 < skew < 2*w:
            result += sign*face.get(i+skew, 0)
    return result


def choose(n, faces, W, least, items):
    m = sum(map(len, faces))
    s = sum(sum(f.values()) for f in faces)
    size = 2*n+2*W-1
    den = size*(W*(W+1)-least*(least-1))
    num = W*W*s*s-size*(4*m*W+2*m*least*(least-1))
    diff = [(i, f[0]-b[0]) for i, _, _, _, f, b in items if f[0] != b[0]]
    for w in range(W, least-1, -1):
        for start in range(2*w):
            twice = 2*sum(signed(face, w, start) for face in faces)
            twice += sum(-d if (i+start)//w % 2 else d for i, d in diff)
            if twice*den >= 2*num:
                return w, start
    raise AssertionError('Signed average failed')


def slab(word, k, local=False):
    if k < 2:
        raise ValueError('Need depth at least two')
    h = word.count('H')
    W = 1+isqrt(h//(4*k))
    low = isqrt(W)
    cut = W+4+h//(2*low) if local else 0
    prefix = word[:max(0, len(word)-cut)]
    runs = list(ripple.plans(prefix, k))
    t, _, a, _ = totals(runs, k)
    n = (t-2)//2
    if n < 1:
        return [(0, 0, j) for j in range(len(word))]
    items = list(isolated.regular(raised.transitions(prefix, k, runs), t, n))
    w, start = choose(n, marks(runs, n, a), W, low, items)
    return raised.pack(word, k, runs, n, w, start, items, local)


def comparison(word):
    runs, _, ell = retained.groups(word)
    h, g, r = word.count('H'), sum(u for _, u in runs), len(runs)
    target = 60*h-6*g-9*(ell+r)
    for k in isolated.DEPTHS:
        yield price(word, k)-target


def run_test(word):
    h = word.count('H')
    return h > 0 and 625*max(comparison(word)) >= h


def sparse(word):
    h = word.count('H')
    g = sum(u for _, u in retained.groups(word)[0])
    return 2500*g <= 381*h


def covered(word):
    return sparse(word) or run_test(word) or spaced.covered(word)


def direct(word, w=None, t=None):
    return max((slab(word, k) for k in isolated.DEPTHS), key=lambda p: score(word, p))


def block(word, w, t):
    options = [linked_sheet.block(word, w, t)]
    options.extend(slab(word, k, True) for k in WEIGHTS)
    return max(options, key=lambda p: score(word, p))


def fast(word):
    # The h <= 153 shortcut in shells.passes assumes this candidate.
    if word.count('H') <= 153:
        return seventy.solve(word)
    trial = None
    if run_test(word):
        trial = direct(word)
        if passes(word, score(word, trial), (3, 4)):
            return trial
    best = spaced.fast(word)
    if trial is not None and score(word, trial) > score(word, best):
        best = trial
    if sparse(word) and not passes(word, score(word, best), (3, 4)):
        best = vacancy.improve(word, best, direct, block)
    return best


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, guarded.RATIO):
        return path
    return shells.exact(word)
