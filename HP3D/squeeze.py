"""Fit an HH run in one column at a flanking single P. See SQUEEZE.md."""

from math import isqrt
from re import finditer

import borrow_slab as slab
import core_returns
from core_returns import RATIO, passes, upper
from fold import score
from shelf import stats
import shells


def plan(word, bound):
    runs = [m.span() for m in finditer('H{2,}', word)]
    sizes = [b-a for a, b in runs]
    n = len(runs)
    selected = {}
    i, end = 0, -1
    while i < n:
        if sizes[i] != 2:
            i += 1
            continue
        j = i
        while (j+1 < n and sizes[j+1] == 2
               and runs[j+1][0] != runs[j][1]+1):
            j += 1
        if (i > end+1 and j+1 < n and runs[i][0] == runs[i-1][1]+1
                and runs[j+1][0] == runs[j][1]+1
                and all(sizes[r] == 2 or sizes[r] % 2 for r in (i-1, j+1))):
            if j-i < bound:
                selected[i] = j
            end = j+1
        i = j+1
    return runs, sizes, selected


def layout(word, scheme, sweep=None):
    """Choose one end per chain. Indices and tile counts outside it stay fixed."""
    runs, sizes, selected = scheme
    left = {i-1 for i in selected}
    off = stop = prev = kept = 0
    tiles, holes, reqs = [], set(), {}
    first = last = -1
    finish = -1
    skip = -1
    for r, ((start, end), m) in enumerate(zip(runs, sizes, strict=True)):
        if r in selected:
            j = selected[r]
            first = r
            last = -1
            if sweep is not None:
                a, b, offset, w = sweep
                # Both end tiles and all intervening columns in one odd row.
                lo, hi = off-3, off+2*(j-r+1)-1+3
                if hi <= a:
                    lo, hi = a-hi, a-lo
                elif lo >= b:
                    lo, hi = lo-b, hi-b
                else:
                    lo = -1
                if lo < 0 or (lo+offset)//w != (hi-1+offset)//w:
                    skip = r+1
                elif (lo+offset)//w % 2:
                    first = -1
                    last = j
        if r == first or r == last:
            d = [2]
        elif m == 2:
            d = [1, 1]
        else:
            d = [2-m % 2]+[2]*((m-1)//2)
            if r in left:
                d.reverse()
        if r:
            inside = word[stop:start].count('H')
            special = inside == 1 and start-stop == 3 and prev == d[0] == 1
            pay = min(2, inside)
            if inside == 1 and word[stop+1] == word[start-2] == 'P':
                pay = 2
            if r == skip:
                pay = 0
            reqs[off-1] = len(tiles), 1 if special else -1, pay
        prev = d[-1]
        kept += m
        stop = end
        holes.update(off+i for i, val in enumerate(d) if val == 1)
        j = 0
        while j < len(d):
            size = (1 if len(d) == 1 else
                    2+int(len(d) % 2 and (j+3 == len(d) if r in left else j == 0)))
            part = tuple(d[j:j+size])
            if r == first or (r == finish and j == 0):
                a, x, before, count = tiles.pop()
                assert start == a+count+1
                tiles.append((a, x, before+part, count+1+sum(part)))
            else:
                tiles.append((start, off, part, sum(part)))
            j += size
            off += size
            start += sum(part)
        if r == last:
            finish = r+1
    return tiles, holes, reqs, kept


def visit(d, count, signs):
    """At a straight compression insert the P at the end of a support."""
    if len(set(signs)) == 1:
        if count == sum(d):
            return slab.order(d, count, signs)
        if signs[0] < 0 and d[-2:] == (1, 2):
            i = len(d)-2
            cap = slab.order(d[:-1], count-3, signs[:-1])
            return cap+((i, 1), (i+1, 0), (i+1, 1))
        if signs[0] > 0 and d[:2] == (2, 1):
            cap = slab.order(d[1:], count-3, signs[1:])
            return ((0, 1), (0, 0), (1, 1))+tuple((i+1, j) for i, j in cap)
    # At a turn keep the endpoints, sending extra beads to the outgoing join.
    return (tuple((0, y) for y in reversed(range(d[0])))+
            tuple((i, 0) for i in range(1, len(d)-1))+
            tuple((len(d)-1, y) for y in range(d[-1])))


def local(word, w, *, force=None):
    reserve = w+6+word.count('H')//w
    base = word[:max(0, len(word)-reserve)]
    scheme = plan(base, isqrt(w))
    initial = layout(base, scheme)
    tiles = initial[0]
    if w < 16 or len(tiles) < 8:
        return [(0, 0, i) for i in range(len(word))]
    k, _ = slab.faces(initial, local=True)
    a, b = tiles[k][1], tiles[k+2][1]
    winner = None
    for offset in range(2*w) if force is None else [force[0]]:
        data = layout(base, scheme, (a, b, offset, w))
        assert (a, b) == (data[0][k][1], data[0][k+2][1])
        _, sides = slab.faces(data, fixed=k)
        for sign in (-1, 1) if force is None else [force[1]]:
            val, chosen = slab.transfers(sides, w, offset, sign, margin=6)
            if winner is None or val > winner[0]:
                winner = val, data, sides, offset, sign, chosen
    _, data, sides, offset, sign, chosen = winner
    path = slab.build(word, data, k, w, offset, sign, chosen, visit=visit)
    return core_returns.finish(word, path, data, sides, w, offset, sign)


def block(word, w, t):
    return max((local(word, w), core_returns.block(word, w, t)), key=lambda p: score(word, p))


def counts(word):
    h, g, r, ell = stats(word)
    _, sizes, selected = plan(word, h)
    y = sizes[1:-1].count(2)
    e = sum(m >= 4 and m % 2 == 0 for m in sizes[1:-1])
    return h, g, r, ell, y, e, len(selected)


def new_class(word):
    h, g, r, ell, y, e, d = counts(word)
    slack = 8*h-62*g+33*r+9*ell-28*y+44*e+72*d+16*max(0, e+2*d-y)
    return h > 0 and 1000*slack >= h


def covered(word):
    return new_class(word) or core_returns.covered(word)


def fast(word):
    prior = core_returns.fast(word)
    if not new_class(word) or passes(word, score(word, prior), (3, 4)):
        return prior
    w = max(16, 1+isqrt(word.count('H')))
    trial = local(word, w, force=(0, 1))
    return max((prior, trial), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
