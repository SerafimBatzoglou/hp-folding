"""Reflection averaging with restored detour H's and intact CROSSING triples."""

from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import accumulate

import crossing
from fold import diff, move, score, split
import lookahead
import mirror_cells
from mirror_cells import RATIO, passes, upper
import row_offsets
import shells
import side_ports
import three_levels
from two_ends import cap

DELTAS = (-2, -1, 1)
BLOCK = -1000


@dataclass
class Row:
    label: int
    indices: list
    sites: frozenset
    owner: int
    tag: int
    changes: tuple = (BLOCK,)*3
    value: int = 0


@cache
def between(A, B, delta):
    return sum((x+dx+delta, y+dy) in A for x, y in B
               for dx, dy in ((0, 0), (1, 0), (0, 1)))


@cache
def inside(B):
    return sum((x+dx, y+dy) in B for x, y in B
               for dx, dy in ((1, 0), (0, 1), (1, -1)))


def gaps(idx):
    return [j-i-1 for i, j in zip(idx, idx[1:])]


def expand(word, labels, kept, *, registered=True):
    """Return rows of scored H sites and the exact covalent deduction."""
    out = []
    counted = set(kept)
    t = i = 0
    while i < len(labels):
        tag = labels[i]
        if tag >= 0:
            ids = (tag,)
        elif tag >= -2:
            ids = three_levels.SHAPES[-1-tag]
        else:
            ids = crossing.paths()[-3-tag][1]
        for j in ids:
            k = row_offsets.size(j)
            idx = kept[t:t+k]
            sites = set(row_offsets.sites(j, len(out) % 2))
            if tag >= 0:
                _, lanes = lookahead.layer(j, i % 2, 0, gaps(idx))
                for a, b, spec in zip(idx, idx[1:], lanes):
                    if b-a > 1:
                        for h, v in ((a+1, 1), (b-1, 2)):
                            if word[h] == 'H':
                                counted.add(h)
                                sites.add(spec[0 if b-a == 2 else v][:2])
            out.append(Row(j, idx, frozenset(sites), i, tag))
            t += k
        i += len(ids)
    if t != len(kept):
        raise ValueError('Incompatible retained list')
    for i, b in enumerate(out):
        a = out[i-1]
        A = a.sites if i else frozenset()
        B = b.sites
        width = row_offsets.width(b.label)
        base = between(A, B, 0)
        b.value = inside(B)+base+width+1
        if i and a.owner != b.owner:
            count = b.indices[0]-a.indices[-1]-1
            dx = (i % 2)*(width-row_offsets.width(a.label))
            if registered:
                assert -count-1 <= dx <= count
            b.changes = tuple(
                between(A, B, d)-base+(width-3 if d < 0 else 0)
                if -count-1 <= dx+d <= count else BLOCK for d in DELTAS)
    return out, sum(i+1 in counted for i in counted)


@cache
def shift(x, y):
    # Vertical opposing-base count changes by wB+wD-8, wB+wD-7 or -1.
    return max([(0, 0)]+[(a+b-pen, d) for a, b, pen, d in zip(x, y, (2, 1, 1), DELTAS)])


def kernel(A, B, band=1):
    return shift(A[0], B[1])[0]+shift(B[0], A[1])[0]


def profile(rows):
    return [(a.changes, b.changes) for a, b in zip(rows[::2], rows[1::2])]


def bonus(rows):
    """Return the numerator and denominator of the untrimmed mean increase."""
    data = profile(rows)
    even = Counter(x for x, y in data)
    odd = Counter(y for x, y in data)
    return sum(n*m*shift(x, y)[0] for x, n in even.items() for y, m in odd.items()), max(1, len(data))


def prepare(word, plan=None):
    if plan is None:
        plan = crossing.plan([i for i, c in enumerate(word) if c == 'H'])
    old, labels, kept = plan
    rows, deduction = expand(word, labels, kept)
    return old, rows, deduction


def estimate(word, plan=None):
    from fractions import Fraction
    old, rows, deduction = prepare(word, plan)
    return old, sum(r.value for r in rows)-deduction, Fraction(*bonus(rows))


def flat(idx):
    return Row(0, idx, row_offsets.sites(0, 0), -1, 0)


def section(rows, i, j):
    """Replace pieces of triples crossing a boundary by separate bare rows."""
    result = []
    for r in rows[i:j]:
        if r.tag < 0 and (r.owner < i or r.owner+3 > j):
            result.append(flat(r.indices[:3]))
        else:
            result.append(r)
    return result


def assemble(rows, shifts, *, offsets=None):
    """Build a strip of whole ordinary moves and complete frozen triples."""
    m = len(rows)//2
    off = [(x, x) for x in accumulate(shifts)] if offsets is None else offsets
    result = []
    i = 0
    while i < len(rows):
        row = rows[i]
        span = 3 if row.tag < 0 else 1
        idx = [s for r in rows[i:i+span] for s in r.indices]
        lengths = gaps(idx)
        if i == m:
            sites, lanes = cap(3, m)
        elif row.tag >= 0:
            sites, lanes = lookahead.layer(row.label, i % 2, 0, lengths)
        elif row.tag >= -2:
            sites, lanes = three_levels.cluster(lengths)
        else:
            _, _, sites, lanes = crossing.paths()[-3-row.tag]

        def place(p):
            x, y, z = p
            if i < m:
                z += i
            elif i > m:
                x, y, z = 2-x, 1-y, 2*m-i-z
            return x+off[z][i > m], y, z

        first = place(sites[0])
        if i:
            sign = (2*(i % 2)-1)*(1 if i <= m else -1)
            n = idx[0]-rows[i-1].indices[-1]-1
            result.extend(row_offsets.bridge(result[-1], first, (sign, 0, 0), n))
        result.append(first)
        for n, p, lane in zip(lengths, sites[1:], lanes):
            if n:
                result.extend(map(place, side_ports.detour(n, lane)))
            result.append(place(p))
        i += span
    return result


def interval(rows, a, b, start, end, *, assign=None):
    lo, hi, d = mirror_cells.span(a, b, 2)
    if not d:
        return 0, [(0, 0, j) for j in range(end-start)]
    i, j, u, v = (2*x for x in (lo, lo+d, hi-d, hi))

    def bare(first, stop, take, left=False):
        idx = [s for r in rows[first:stop] for s in r.indices]
        idx = idx[-take-1:-1] if left else idx[:take]
        return [flat(idx[k:k+3]) for k in range(0, take, 3)]

    first = section(rows, i, j)
    second = section(rows, u, v)
    selected = (bare(2*a, i, 6, True)+first+bare(j, u, 12)
                +second+bare(v, 2*b, 3))
    increments = [0]*(len(selected)//2+1)
    price = 0
    for t in range(1, 2*d-1):
        low, high = first[t], second[-1-t]
        if min(first[t-1].owner, low.owner, second[-2-t].owner, high.owner) >= 0:
            val, delta = shift(low.changes, high.changes)
            increments[2+t] = delta
            price += low.value+high.value+val
    offsets = None
    if assign is not None:
        price, offsets = assign(first, second)
    path = assemble(selected, increments, offsets=offsets)
    idx1, idx2 = selected[0].indices[0], selected[-1].indices[-1]
    return price, side_ports.arms(path, idx1-start, end-1-idx2)


def realization(word, rows, deduction, k, *, assign=None):
    n = len(rows)//2
    output = []
    price = 0
    for a, b in ((0, k), (k, n)):
        if a == b:
            continue
        start, end = rows[2*a].indices[0], rows[2*b-1].indices[-1]+1
        v, path = interval(rows, a, b, start, end, assign=assign)
        price += v
        x, y, z = output[-1] if output else (0, 0, -1)
        dist = start-len(output)+1
        output.extend((x, y, z+i) for i in range(1, dist))
        offset = diff((x, y, z+dist), path[0])
        output.extend(move(p, offset) for p in path)
    x, y, z = output[-1] if output else (0, 0, -1)
    output.extend((x, y, z+i+1) for i in range(len(word)-len(output)))
    return price-deduction, output


def direct(word, plan=None):
    old, rows, deduction = prepare(word, plan)
    n = len(rows)//2
    k = mirror_cells.average_split(profile(rows), kernel=kernel) if n else 0
    return max((realization(word, rows, deduction, t) for t in sorted({n, k})),
               key=lambda p: score(word, p[1]))


CYCLE = (3, 3, -5, 0, 0, 0, 3, 7, 3, 0, -3, 1, 2, 64, 64, -31, 0, 0, 0, 61)


@cache
def catalogue():
    """Tuples of move length, accepted masks and obligatory outgoing bit."""
    data = []
    i = 0
    while i < len(CYCLE):
        j = CYCLE[i]
        if j >= 0:
            n, _, masks, _ = lookahead.catalogue()[j]
            i += 1
        else:
            _, _, sites, lanes = crossing.paths()[-3-j]
            n = len(sites)
            mask = sum((v is not None) << p for p, v in enumerate(lanes))
            masks = frozenset(x for x in range(1 << (n-1)) if x & mask == x)
            i += 3
        data.append((n, masks, i in (13, 19)))
    return tuple(data)


def accepts(bits):
    if len(bits) != 93:
        return False
    p = 0
    for n, masks, must in catalogue():
        if int(bits[p:p+n-1][::-1], 2) not in masks or must and bits[p+n-1] == '0':
            return False
        p += n
    return True


def match(word):
    gaps = split(word)[1]
    flags = ''.join('1' if x else '0' for x in gaps)
    total = 22*flags.count('1')+9*('0'+flags).count('01')+9*sum(x >= 2 for x in gaps)
    for rev, seq in enumerate((flags, flags[::-1])):
        for start in range(min(93, len(seq)-92)):
            n = (len(seq)-start)//93
            if total >= 1200*n and all(accepts(seq[i:i+93])
                                       for i in range(start, start+93*n, 93)):
                return bool(rev), start, n
    return None


def blocks(word, data):
    rev, start, n = data
    src = word[::-1] if rev else word
    kept = [i for i, c in enumerate(src) if c == 'H'][start:start+93*n]
    _, path = direct(src, (0, CYCLE*n, kept))
    return path[::-1] if rev else path


def block(word, w, t):
    """Optional mixed competition at a dyadic core."""
    import cluster_gain
    return max((cluster_gain.block(word, w, t), direct(word)[1]),
               key=lambda path: score(word, path))


def covered(word):
    return match(word) is not None or mirror_cells.covered(word)


def fast(word):
    data = match(word)
    if data is not None:
        path = blocks(word, data)
        if passes(word, score(word, path), (3, 4)):
            return path
        return max((path, mirror_cells.fast(word)), key=lambda w: score(word, w))
    return mirror_cells.fast(word)


def solve(word):
    path = fast(word)
    v = score(word, path)
    if passes(word, v, (3, 4)) or (not covered(word) and passes(word, v, RATIO)):
        return path
    return shells.exact(word)
