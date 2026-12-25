"""Use local gains above the general guarantee to pay for the rest of a chain."""

from collections import deque

import diagonal_slab
import drift
from fold import diff, move, score, split
import guarded
from overlap import passes
import retained
import row_neighbors
from scales import join
import seventy
import shells
import special
import variable

SCALE = 3*4250*160
SLABS = tuple(diagonal_slab.WEIGHTS)
MODES = ('compact', 'wide', 'bar', 'dense', 'sparse', *SLABS)


def prices(gaps):
    """Scaled one-position prices and the upper expression divided by 160."""
    before = 0
    start = 0
    for ix, gap in enumerate(gaps+[0]):
        if ix == start:
            stop = start
            while stop < len(gaps) and not gaps[stop]:
                stop += 1
            length = stop+1-start
            totals = [diagonal_slab.decision(*key, length)[0]*(SCALE//64) for key in SLABS]
        g, r, l = int(gap > 0), int(gap > 0 and not before), int(gap > 1)
        upper = 3*(21250-2119*g-3153*r-3216*l)
        columns = [None if g else 5*SCALE, None if l else (7+2*g)*(SCALE//2),
                   (8+3*g)*(SCALE//3), (726-100*g-140*r)*(SCALE//200),
                   (739-150*g-109*r)*(SCALE//200)]
        i = ix-start
        columns.extend((i+1)*v//length-i*v//length for v in totals)
        yield [x-119*upper if x is not None else None for x in columns], upper
        before = g
        if g:
            start = ix+1


def scan(word):
    """Maximum premium, requirement, and selected disjoint H intervals."""
    _, gaps, _ = split(word)
    h = word.count('H')
    if not h:
        return 0, 0, []
    b = h.bit_length()
    sums = [0]*len(MODES)
    starts = [None]*len(MODES)
    low = [0]*len(MODES)
    wait = deque()
    premium = 0
    need = 3*h
    trace = [None]
    for end, (values, u) in enumerate(prices(gaps), 1):
        need += u
        wait.append([premium-z for z in sums])
        new = wait.popleft() if end >= b else None
        trace.append(None)
        for m, v in enumerate(values):
            if v is None:
                low[m] = end
                starts[m] = None
                continue
            sums[m] += v
            if new is None or end-b < low[m]:
                continue
            if starts[m] is None or starts[m][0] < new[m]:
                starts[m] = new[m], end-b
            value, i = starts[m]
            if value+sums[m] > premium:
                premium = value+sums[m]
                trace[end] = i, MODES[m]
    out = []
    while h:
        if trace[h] is None:
            h -= 1
        else:
            i, mode = trace[h]
            out.append((i, h, mode))
            h = i
    return premium, need, out[::-1]


def new_class(word):
    premium, need, _ = scan(word)
    return premium >= need


def covered(word):
    return new_class(word) or row_neighbors.covered(word)


def bar(part):
    """Use the six-site A layer even when no long gaps force it."""
    gs = split(part)[1]
    def layers():
        for z, i in enumerate(range(0, len(gs)+1, 6)):
            pts = drift.bar(0)
            if z % 2:
                pts.reverse()
            yield 0, [(x, y, z) for x, y in pts[:len(gs)+1-i]]
    return drift.build(0, gs, 0, layers(), bars=drift.SMALL[:1])


def rest(part, block=guarded.block):
    """Dyadic core competition, reserving one H at the bottom."""
    hpos = [i for i, c in enumerate(part) if c == 'H'][1:]
    a = (max(1, (len(hpos)-1).bit_length())-1).bit_length()
    best = variable.direct(part)
    size = 512
    while size <= len(hpos):
        w = size >> max(3, a//2)
        t = max(1, min(size >> a, w//4))
        if w >= 2*t+6:
            walk = join(part, hpos, size, lambda core: block(core, w, t))
            if score(part, walk) > score(part, best):
                best = walk
        size *= 2
    return best


def local(part, mode):
    if mode is None:
        return rest(part)
    if mode == 'compact':
        return special.compact(part)
    if mode == 'wide':
        return variable.direct(part)
    if mode == 'bar':
        return bar(part)
    if mode in ('sparse', 'dense'):
        return retained.guarded(part) if part.count('H') >= 224 else bar(part)
    return diagonal_slab.slab(part, *mode, local=True)


def fill(h, selected):
    prev = 0
    for i, j, mode in selected:
        if i > prev:
            yield prev, i, None
        yield i, j, mode
        prev = j
    if prev < h:
        yield prev, h, None


def direct(word, selected=None, *, choose=local):
    if selected is None:
        selected = scan(word)[2]
    at = [i for i, c in enumerate(word) if c == 'H']
    path = []
    x, y, z = 0, 0, -1
    for i, j, mode in fill(len(at), selected):
        part = word[at[i]:at[j-1]+1]
        walk = choose(part, mode)
        dist = at[i]-len(path)+1
        path.extend((x, y, z+d) for d in range(1, dist))
        shift = diff((x, y, z+dist), walk[0])
        path.extend(move(p, shift) for p in walk)
        x, y, z = path[-1]
    path.extend((x, y, z+d+1) for d in range(len(word)-len(path)))
    return path


def fast(word):
    if word.count('H') <= 153:
        return seventy.solve(word)
    value, need, selected = scan(word)
    if value < need:
        return row_neighbors.fast(word)
    path = direct(word, selected)
    if passes(word, score(word, path), (3, 4)):
        return path
    return max((path, row_neighbors.fast(word)), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
