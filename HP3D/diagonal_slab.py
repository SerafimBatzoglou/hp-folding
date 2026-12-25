"""Price only transverse blockers of rises on slab rows. See DIAGONAL_SLAB.md."""

from fractions import Fraction
from math import isqrt
from re import finditer

from fold import score
import guarded
import linked_sheet
from overlap import passes
import piecewise
import retained
import ripple
import seventy
import shells
import vacancy

# (depth, eight times the tangent point, use both ends) -> comparison weight
WEIGHTS = {(2, 2, 1): 648814, (3, 2, 1): 200780, (4, 1, 1): 64039,
           (6, 1, 1): 21744, (8, 0, 1): 36104, (8, 0, 0): 28519}
PRICE = (4359049496, 1155536840, 10**9)


def decision(k, p, ends, m):
    """64 times the additive price, tiles, cuts, holes, rises, extra H."""
    if m < 2:
        return (0,)*6
    best = (0,)*6
    t, r = divmod(m, 2*k)
    if t:
        a = min(r, 2*t-2)
        c = int(a < r)
        value = (10*k-3)*t+1+max(0, 2*a-1)-ends+a+c
        best = max(best, (64*value-8*p*(a+2*c)-p*p*t, t, 0, 0, a, c))
    if r:
        t += 1
        d = 2*k-r
        for q in (0, min(2*t, d)):
            e = d-q
            if e and not 2 <= max(2, e) <= k-bool(q):
                continue
            value = ((10*k-3)*t+1-8*q+max(0, q-1)-11*e+max(0, 2*e-3)
                     + ends*(int(q == 2*t)-int(not q)))
            best = max(best, (64*value+16*p*q-p*p*t, t, q, e, 0, 0))
    return best


def plan(word, k, p, ends):
    """RIPPLE run records, total tiles, twice the imbalance, nonlinear price in 64ths."""
    runs = []
    T = M = value = 0
    prev = None
    for run in finditer('H+', word):
        b, t, q, e, a, c = decision(k, p, ends, len(run[0]))
        if not t:
            continue
        runs.append((run.start(), T, t, q, e, a))
        T += t
        M += 2*q-a-2*c
        first = bool(q) if ends else bool(q == 2*t or q % 2)
        if prev is not None:
            value += 64*((not prev and not first) if ends else (prev and first))
        prev = q == 2*t or bool(ends and q and q % 2 == 0)
        value += b
    if T:
        value += Fraction((4*M-p*T)**2, T)
    return runs, T, M, value


def marks(word, k, runs, n, ends, *, shift=None):
    """Per face, fixed cuts and two sets of high sites indexed by row parity."""
    faces = [(set(), set(), set()) for _ in range(2)]
    total = runs[-1][1]+runs[-1][2]
    def add(j, label):
        if j < 2*n:
            faces[0][label].add(2*n-1-j)
        elif j >= 2*(total-n):
            faces[1][label].add(j-2*(total-n))
    for index, (left, offset, t, q, e, a) in enumerate(runs):
        j = 2*offset
        if q and q != 2*t and q % 2 == 0 and ends:
            add(j+2*t-1, 0)
            for d in range(q-1):
                add(j+d, 0)
        else:
            cut = int(q % 2 == 0 and q < 2*t)
            for d in range(cut, cut+q):
                add(j+d, 0)
        start = 1+2*int(shift is not None and shift(t, q, a))
        for d in range(start, start+a):
            add(j+d, 1)
            add(j+d+a % 2, 2)
        hi = left+2*k*t-q-e+a
        if hi < len(word) and word[hi] == 'H' and index+1 < len(runs):
            # With just HP and the facing column shortened, the H can switch rays.
            if 2*n <= j+2*t <= 2*(total-n):
                continue  # Require regular tiles on both sides of this join.
            nxt, _, t2, q2, _, _ = runs[index+1]
            low = bool(q2) if ends else bool(q2 == 2*t2 or q2 % 2)
            add(j+2*t-1, 1)
            add(j+2*t-1+int(low and nxt-hi == 2), 2)
    return faces


def cross(face, w, start):
    q, even, odd = face
    result = 0
    for i in q | even | odd:
        row, col = divmod(i+start, w)
        d = 2*(w-col)-1
        a, b = (odd, even) if row % 2 else (even, odd)
        # Only same-x neighbors can block the extra diagonal to a base site.
        result -= (i in q and i+d in b)+(i in a and i+d in q)
        for s in (d, d+(1 if row % 2 else -1)):
            if 1 < s < 2*w:
                result += (i in q and i+s in q)+(i in a and i+s in b)
    return result


def choose(faces, W, low, T, M):
    best = None
    for w in range(W, low-1, -1):
        for start in range(2*w):
            j = sum(cross(face, w, start) for face in faces)
            if 4*T*j >= M*M:
                return w, start
            if best is None or j > best[0]:
                best = j, w, start
    return best[1:]


def slab(word, k, p, ends, local=False):
    h = word.count('H')
    W = 1+isqrt(h//(4*k))
    low = isqrt(W)
    cut = W+4+h//(2*low) if local else 0
    prefix = word[:max(0, len(word)-cut)]
    runs, T, M, _ = plan(prefix, k, p, ends)
    n = (T-2)//2
    if n < 1:
        return [(0, 0, j) for j in range(len(word))]
    faces = marks(prefix, k, runs, n, ends)
    w, start = choose(faces, W, low, T, M)
    return ripple.pack(word, k, runs, n, w, start, local, ends=ends)


def comparison(word):
    groups, _, ell = retained.groups(word)
    h, g, r = word.count('H'), sum(u for _, u in groups), len(groups)
    for key in WEIGHTS:
        yield plan(word, *key)[-1]-4*(60*h-6*g-9*(ell+r))


def run_test(word):
    h = word.count('H')
    return h > 0 and 625*max(comparison(word)) >= 4*h


def sparse(word):
    return 10000*sum(u for _, u in retained.groups(word)[0]) <= 1531*word.count('H')


def covered(word):
    return sparse(word) or run_test(word) or piecewise.covered(word)


def direct(word, w=None, t=None):
    return max((slab(word, *key) for key in WEIGHTS), key=lambda s: score(word, s))


def block(word, w, t):
    walks = [linked_sheet.block(word, w, t)]
    walks.extend(slab(word, *key, local=True) for key in WEIGHTS)
    return max(walks, key=lambda s: score(word, s))


def fast(word):
    if word.count('H') <= 153:
        return seventy.solve(word)
    trial = direct(word) if run_test(word) else None
    if trial is not None and passes(word, score(word, trial), (3, 4)):
        return trial
    best = piecewise.fast(word)
    if trial is not None and score(word, trial) > score(word, best):
        best = trial
    if sparse(word) and not passes(word, score(word, best), (3, 4)):
        return vacancy.improve(word, best, direct, block)
    return best


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, guarded.RATIO):
        return path
    return shells.exact(word)
