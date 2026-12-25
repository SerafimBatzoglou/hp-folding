"""Choose sparse or low-triple intervals and pay for all remaining H's."""

from math import lcm

from fold import score, split
import guarded
import interval_gain
import linked_sheet
from overlap import passes
import profile_triples as previous
import rungs
import shells
import surface_shift

WEIGHTS = {(2, 0, 0, 20, 2, 0, 0, 0): 506350,
           (3, 2, 0, 15, 1, 0, 0, 3): 260366,
           (4, 1, 0, 8, 2, 0, 0, 2): 23354,
           (4, 2, 0, 8, 2, 0, 0, 2): 69869,
           (5, 0, 1, 13, 0, 10, 3, 0): 64427,
           (8, 0, 1, 7, 1, 5, 4, 0): 22691,
           (8, 0, 2, 7, 1, 5, 4, 0): 27526,
           (10, 0, 2, 7, 1, 6, 6, 0): 9751,
           (12, 0, 0, 4, 1, 3, 3, 0): 15666}
PRICE = 4407217001, 1798815390, 10**9
SCALE = lcm(4250*160, 20*2000, 25*10**7)
TRIPLE = SCALE//20*19
SPARSE = SCALE//25*83


def scan(word):
    """Exact scaled surplus and disjoint half-open H intervals attaining it."""
    gaps = split(word)[1]
    h = word.count('H')
    b = h.bit_length()
    if not h:
        return 0, []
    flags = [int(n > 0) for n in gaps]+[0]*3
    first = set()
    start = 0
    for j in range(h):
        if not flags[j]:
            if j-start >= 3 and gaps[start] == gaps[j-1] == 1:
                first.add(start)
            start = j+1

    g, t, brackets = [0], [0], [0]
    for i in range(h):
        g.append(g[-1]+flags[i])
        t.append(t[-1]+flags[i]*flags[i+1]*flags[i+2])
        brackets.append(brackets[-1]+int(i in first))

    dp = [0]
    trace = [None]
    best_t = best_g = None
    for end in range(1, h+1):
        u = end-1
        positive = flags[u]
        group = positive and (not u or not flags[u-1])
        long = positive and gaps[u] >= 2
        cost = (21250-2119*positive-3153*group-3216*long)*(SCALE//(4250*160))
        dp.append(dp[-1]-cost)
        trace.append(None)
        if end < b:
            continue
        i = end-b
        for_t = dp[i]+TRIPLE*t[i]-(TRIPLE//2000)*13*i, i
        for_g = (dp[i]+SPARSE*g[i]-(SPARSE//10000)*1547*i
                 -(SPARSE//10**7)*870922*brackets[i]), i
        best_t = for_t if best_t is None else max(for_t, best_t)
        best_g = for_g if best_g is None else max(for_g, best_g)
        trip = best_t[0]+(TRIPLE//2000)*13*end-TRIPLE*t[max(0, end-3)]
        sparse = (best_g[0]+(SPARSE//10000)*1547*end-SPARSE*g[end-1]
                  +(SPARSE//10**7)*870922*brackets[end])
        for value, left, mode in ((trip, best_t[1], 'triples'), (sparse, best_g[1], 'sparse')):
            if value > dp[end]:
                dp[end] = value
                trace[end] = left, mode
    selected = []
    end = h
    while end:
        if trace[end] is None:
            end -= 1
        else:
            i, mode = trace[end]
            selected.append((i, end, mode))
            end = i
    return dp[-1], selected[::-1]


def new_class(word):
    return 'H' in word and scan(word)[0] >= 0


def covered(word):
    return new_class(word) or previous.covered(word)


def block(word, w, t):
    paths = [linked_sheet.block(word, w, t)]
    paths.extend(surface_shift.slab(word, key, local=True, join_credits=rungs.credits)
                 for key in WEIGHTS)
    return max(paths, key=lambda p: score(word, p))


def local(part, mode):
    return interval_gain.rest(part, {None: guarded.block, 'triples': previous.block,
                                     'sparse': block}[mode])


def direct(word, selected=None):
    if selected is None:
        selected = scan(word)[1]
    # Each removed cut changes the signed counts by only a bounded amount.
    merged = []
    for first, end, label in selected:
        if merged and merged[-1][1:] == (first, label):
            first = merged.pop()[0]
        merged.append((first, end, label))
    return interval_gain.direct(word, merged, choose=local)


def fast(word):
    if word.count('H') <= 153:
        return previous.fast(word)
    price, selected = scan(word)
    if price < 0:
        return previous.fast(word)
    if previous.new_class(word):
        trial = previous.fast(word)
        if passes(word, score(word, trial), (3, 4)):
            return trial
    else:
        trial = None
    path = direct(word, selected)
    if passes(word, score(word, path), (3, 4)):
        return path
    if trial is None:
        trial = previous.fast(word)
    return max((trial, path), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
