"""Use the actual phase of each repair when testing its two upper rows. See PHASE.md."""

from collections import defaultdict
from itertools import accumulate, groupby

import cascade
import fourth
import guarded
import shells
import slide
import upper_hole
import upstream
import vacancy
from diagonal import D, M, T
from fold import score, split
from overlap import passes

BASE = max(upper_hole.END.values())+1
PAIR, SINGLE, FAR = range(BASE, BASE+3)
SAFE = {k: BASE+3+h for h, k in enumerate(sorted({j for _, j, _, _ in guarded.RULES}))}


def masks(gs):
    result = []
    for p, (bits, shifts) in enumerate(upper_hole.masks(gs)):
        q = 1-2*p
        assert len(bits) == BASE
        extra = tuple(bytearray(len(gs)) for _ in range(3+len(SAFE)))
        pair, single, far = extra[:3]
        for i in range(2, len(gs)-2):
            pair[i] = not bits[M][i] and not bits[M][i+q]
            single[i] = bits[T][i+q]
            far[i] = (gs[i] < 2 and gs[i+q] < 2 and not bits[D][i+2*q]
                      and not (gs[i] == 1 and bits[D][i-q]))
            # A lower vacancy could need our station at either phase.
            if not any(gs[j] == 1 and bits[D][j-q] for j in (i, i-q)):
                for k, flag in SAFE.items():
                    extra[flag-BASE][i] = bits[k][i]
        result.append((bits+extra, shifts))
    return result


def change(factor, mask):
    return factor[0], mask, factor[2]


def replace(factors):
    i, j, b, c, *lower = factors
    yield (i, j, change(b, PAIR), change(c, FAR), *lower)
    yield (i, change(j, SAFE[j[1]]), change(b, SINGLE), change(c, FAR), *lower)


def terms(w, t, n, reference=upper_hole.terms):
    """Unshifted products for the core mean. Only factors 2 and 3 can shift."""
    for price, factors in reference(w, t, n):
        if len(factors) >= 4 and factors[2][1] == guarded.CLEAR:
            assert factors[3][1] == guarded.CLEAR
            for test in replace(factors):
                yield price, test
        else:
            yield price, factors


def hit(factors, data, off):
    return all(data[a//2 % 2][0][k][i+off[a]] for a, k, i in factors)


def phase(factors, off, pairs):
    a, _, v = factors[0]
    i = v+off[a]
    q = 1-2*(a//2 % 2)
    if min(i, i+q) in pairs:
        return 0
    assert min(i, i-q) in pairs
    return 1


def shift(factors):
    for h in (2, 3):
        a, k, i = factors[h]
        factors[h] = a, k, i-(1-2*(a//2 % 2))


def reliable(source, w, t, sums):
    a, _, i = source
    z = a//2
    y = a % 2 ^ z % 2
    x = (2*w*(z+1)-1-y-i if a % 2 else i+1-y-2*w*z)
    if x+2*t*(2*y-1) not in slide.band(w, t):
        return False
    p = sums[z % 2][D]
    j = i-t if z % 2 == 0 else i+t
    return p[j+t]-p[j] < t


def choose(gs, data, w, t, n, trace=None):
    # Upstream rows are fixed last. When b is next we can already tell
    # whether the source starts a repair or belongs to the preceding one.
    order = [slide.row(0, z) for z in reversed(range(n))]+[slide.row(1, z) for z in range(n)]
    sums = [[list(accumulate(mask, initial=0)) for mask in flags] for flags, _ in data]
    by_row = [[] for _ in order]
    delayed = [[] for _ in order]
    for price, factors in terms(w, t, n):
        factors = list(factors)
        if len(factors) >= 4 and factors[2][1] in (PAIR, SINGLE):
            if not reliable(factors[0], w, t, sums):
                continue
            delayed[factors[2][0]].append(factors)
        for a, _, _ in factors:
            by_row[a].append((price*t**(5-len(factors)), factors))
    off = [0]*len(order)
    fixed = set()
    for a in order:
        pairs = None
        for f in delayed[a]:
            low = f[:2]+f[4:]
            assert all(row in fixed for row, _, _ in low) and f[3][0] not in fixed
            if not hit(low, data, off):
                continue
            if pairs is None:
                pairs = vacancy.plan(gs, w, t, off, data)[1][2]
            if phase(f, off, pairs):
                shift(f)
                if trace is not None:
                    trace.append(tuple(f))
        cost = [0]*t
        for c, factors in by_row[a]:
            for b, mask, j in factors:
                p = b//2 % 2
                if b == a:
                    values, start = data[p][0][mask], j
                elif b in fixed:
                    c *= t*data[p][0][mask][j+off[b]]
                else:
                    s = sums[p][mask]
                    c *= s[j+t]-s[j]
            if c:
                for h in range(t):
                    cost[h] += c*values[start+h]
        off[a] = min(range(t), key=cost.__getitem__)
        fixed.add(a)
    return off


def plan(gs, w, t, off, data, log=None):
    result = cascade.plan(gs, w, t, off, data)
    pts, (slots, spare, pairs), special = result
    selected = defaultdict(dict)
    moves = {}
    for (y, z, x), event in guarded.events(w, t, len(off)//2):
        if not hit(event[:2]+event[4:], data, off):
            continue
        used = phase(event, off, pairs)
        for f in replace(event):
            tests = list(f)
            if used:
                shift(tests)
            if not hit(tests, data, off):
                continue
            a, kind, v = event[0]
            i = v+off[a]
            q = 1-2*(z % 2)
            first = i-used*q
            start = min(first, first+q)
            assert i not in selected[start]
            selected[start][i] = kind
            b, mode, index = tests[2]
            if mode == SINGLE:
                # The upper row scans in the opposite sequence direction.
                moves[start] = index+off[b]-q
            if log is not None:
                log.append((i, start, mode, used, guarded.PRICE[kind]))
    for start, hits in selected.items():
        x, y, z = pts[start+1]
        q = 1-2*(z % 2)
        i = start+int(q < 0)
        j = i+q
        extra = 3 if hits.get(j) == guarded.FINAL_LONG else 0
        assert sum(guarded.PRICE[k] for k in hits.values()) <= (2 if gs[j] == 1 else 6+extra)
        assert i not in special and j not in special
        left, mid, right = upstream.route(gs[i], gs[j], slots[i], slots[j], 2*y-1)
        if start in moves:
            k = moves[start]
            assert gs[k] == 1 and k not in spare and k not in special and slots[k] == mid
            special[k] = [pts[start+1]]
        pairs.remove(start)
        special[i] = left[::q]
        special[j] = right[::q]
        pts[start+1] = mid
    return upper_hole.apply(gs, w, t, off, data, result)


def sheet(word, w, t):
    head, gs, tail = split(word)
    n = (len(gs)+1)//(2*w) if w else 0
    if t < 1 or w < 2*t+6 or n < 1:
        raise ValueError('Need t >= 1, w >= 2t+6 and at least 2w H sites')
    data = masks(gs)
    off = choose(gs, data, w, t, n)
    return slide.build(head, gs, tail, *plan(gs, w, t, off, data))


def core(gs):
    counts = [[sum(row) for row in flags] for flags, _ in masks(gs)]
    g = sum(k > 0 for k in gs)
    ell = sum(k >= 2 for k in gs)
    r = sum(k > 0 and not (i and gs[i-1]) for i, k in enumerate(gs))
    return cascade.margin(counts, len(gs)+1, g, r, ell, terms)


def block(word, w, t):
    return max((fourth.block(word, w, t), sheet(word, w, t)),
               key=lambda path: score(word, path))


def fast(word):
    path = fourth.fast(word)
    if word.count('H') < 512 or passes(word, score(word, path), (3, 4)):
        return path
    return vacancy.improve(word, path, sheet, block)


def predictions(gs):
    h = len(gs)+1
    for j in range(9, h.bit_length()):
        size = 1 << j
        yield sum(core(gs[i:i+size-3]) for i in range(0, h-size+1, size))


def mixed(gs):
    """Partition at zero runs. A group may have up to 64 positive blocks."""
    runs = iter(groupby(gs, bool))
    prefix = [(0, 0, 0, 0)]
    reachable = [True]
    for pos, entries in runs:
        body = list(entries)
        zeros = sum(1 for _ in next(runs, (False, ()))[1])
        if not pos or zeros < 2:
            return False
        d, z, r, s = prefix[-1]
        if body == [1]:
            s += 1
        elif len(body) >= 7 and body[0] == body[-1] == 1 and min(body[1:-1]) >= 2:
            d, r = d+len(body)-2, r+1
        else:
            return False
        z += zeros
        ok = False
        for j in range(max(0, len(prefix)-64), len(prefix)):
            if not reachable[j]:
                continue
            a, b, c, e = prefix[j]
            x, y, m, k = d-a-5*(r-c), z-b, r-c, s-e
            lo = 81*x+420*m-50*min(k, 3*m)+60*max(k-3*m, 0)
            if lo <= 30*y <= 117*x+660*m+120*k:
                ok = True
                break
        prefix.append((d, z, r, s))
        reachable.append(ok)
    return len(prefix) > 1 and reachable[-1]


def new_class(word):
    _, gs, _ = split(word)
    if mixed(gs):
        return True
    values = list(predictions(gs))
    return bool(values) and 10000*sum(values) >= (len(gs)+1)*len(values)


def covered(word):
    return new_class(word) or fourth.covered(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, guarded.RATIO):
        return path
    return shells.exact(word)
