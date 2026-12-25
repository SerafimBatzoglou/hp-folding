"""Choose consecutive row offsets with a common turn to use lower vacancies."""

from collections import Counter, defaultdict
from fractions import Fraction
from re import compile

import deletions
import either
import exchange
from fold import score, split
import guarded
from overlap import passes
import shells
import slide
import windows

HISTORY = either.HISTORY
PIECES = {217: ('2'*36+'12'*16+'112'*6+'1'+'000001'*5, 3),
          296: ('2'*48+'12'*24+'112'*8+'1'+'000001'*8, 4)}
NEXT = compile('('+'|'.join(s for s, _ in PIECES.values())+'|2)0{23,}')


def source(v):
    return v[-3:-1] == b'\x02\x01' and v[-4] != 2 and all(v[1:-1])


def upstairs(v, wide):
    # Upper and far windows centered one index toward the successor.
    sites = (-5, -4, -3) if wide else (-4,)
    if any(v[j] != 2 and v[j+1] == 2 and v[j+2] in (2, 3) for j in sites):
        return -1
    if any(v[j] == 2 and v[j+1] == 1 for j in sites):
        return 2
    if any(2 in v[j:j+2] for j in sites):
        return 1
    return 3 if any(not v[j] and v[j+1] in (0, 1) for j in sites) else 0


def clear(v, wide):
    return any(all(v[j+k] not in (2, 3) for k in range(3))
               for j in ((-5, -4, -3) if wide else (-4,)))


def reward(t, rows, wide=True):
    """Ordinary credits summed over seven independent rows, before halving."""
    a, b, c, upper, far, across, side = rows
    ns = sum(n for v, n in a.items() if source(v))
    if not ns:
        return 0
    area = slice(None) if wide else slice(1, -1)
    nb = sum(n for v, n in b.items() if all(j == 2 for j in v[area]))
    if not nb:
        return 0
    nc = lost = 0
    for v, n in c.items():
        if all(v[area]):
            nc += n
            lost += n*(b'\x02\x01' in (v[-5:-1] if wide else v[-4:-2]))
    if not nc:
        return 0
    p = Counter()
    for v, n in upper.items():
        p[upstairs(v, wide)] += n
    good = t-p[-1]
    risk = sum(n for v, n in far.items() if clear(v, wide))
    debit = (p[1]+2*p[2])*t+p[3]*risk
    other = sum(n for v, n in across.items() if 2 in (v[-4:] if wide else v[-3:-1]))
    other += sum(n for v, n in side.items() if 2 in (v[-4:-1] if wide else v[-3:-2]))
    return ns*nb*t**2*(good*((6*nc-lost)*t-other*nc)-debit*nc)


def margin(h, g, ell, r, views):
    gain = sum(reward(h, (a, b, a, b, a, a, b)) for a, b in (views, views[::-1]))
    return either.margin(h, g, ell, r, views)+Fraction(gain, 4*h**6)


def predictions(gs, history=HISTORY):
    return windows.predictions(gs, evaluate=margin, history=history)


def views_at(p, rows, w):
    x, y, z = p
    u = 2*y-1
    def view(f, level, i):
        return slide.row(f, level), slide.index(f, level, i, w)
    return (*rows[:3], view(y, z+u, x-u), view(y, z+2*u, x-u),
            view(1-y, z, x), view(1-y, z+u, x))


def paired(b, off, pairs):
    row, v = b
    j = v+off[row]
    return j-row//2 % 2 in pairs


def plan(gs, w, t, off, data, log=None, *, history=HISTORY):
    def restore(result, labels):
        pts, (slots, spare, pairs), special = result
        avoid = set()
        for p, (rows, _) in deletions.centers(w, t, len(off)//2, history=history):
            x, y, z = p
            u, q = 2*y-1, (-1)**z
            i = rows[0][1]+off[rows[0][0]]
            if gs[i] < 2 or gs[i+q] != 1 or not paired(rows[1], off, pairs):
                continue
            def view(row, v):
                return deletions.window(labels[row//2 % 2], v+off[row], (-1)**(row//2), history)
            options = [{view(*v): 1} for v in views_at(p, rows, w)]
            gain = reward(1, options, False)
            if not gain:
                continue
            hole = (x, y, z-u)
            start = min(i, i+q)
            assert i not in spare and i+q not in spare and p not in avoid and hole not in avoid
            moved = start not in pairs
            if moved:
                assert i in special and i+q in special and pts[start+1] == (x-u, y+u, z+u)
                high = rows[4][1]+off[rows[4][0]]-q
                if gs[high] == 1:
                    assert special[high] == [p]
                    del special[high]
                del special[i], special[i+q]
                pts[start+1] = p
            else:
                pairs.remove(start)
            assert i not in special and i+q not in special and pts[start+1] == p
            spare[i] = slots[i+q], q < 0
            special[i+q] = [hole]
            avoid.update((p, hole))
            if log is not None:
                log.append((p, gain, moved))
        return avoid
    return either.plan(gs, w, t, off, data, history=history, before=restore)


def choose(gs, w, t, n, data, trace=None, *, history=HISTORY, objective=either.price):
    """Reveal offsets from the lower rows up, first on face zero."""
    labels = windows.labels(gs, data)
    options, mass, inside = {}, {}, {}
    by_row = defaultdict(list)
    for p, (rows, opposite) in deletions.centers(w, t, n, history=history, full_opposite=True):
        extra = views_at(p, rows, w)
        views = set(rows).union(*opposite, extra)
        for a in {i for i, _ in views}:
            by_row[a].append((p, rows, opposite, extra))
        for i, v in views:
            if (i, v) not in mass:
                opts = [deletions.window(labels[i//2 % 2], v+s, (-1)**(i//2), history)
                        for s in range(t)]
                options[i, v] = opts
                mass[i, v] = Counter(opts)
                inside[i, v] = Counter(opts[1:-1])

    def values(views):
        return [mass[v] for v in views]

    off = [0]*(2*n)
    fixed, starts = set(), set()

    def cost(terms, local=()):
        total = 0
        for p, rows, opposite, extra in terms:
            total += objective(t, values(rows), list(map(values, opposite)))
            if rows[0][0] in fixed:
                if p in starts or p in local:
                    total -= 2*t**3*reward(t, values(extra), False)
            elif t+history+5 < p[0] < w-t-history-6:
                total -= t**3*reward(t, [inside[extra[0]], *values(extra[1:])])
        return total

    for y, levels in ((0, reversed(range(n))), (1, range(n))):
        for z in levels:
            a = slide.row(y, z)
            terms = by_row[a]
            views = {v for _, rows, opposite, extra in terms
                     for v in set(rows).union(*opposite, extra) if v[0] == a}
            own = [(p, rows[1]) for p, rows, _, _ in terms if rows[0][0] == a]
            def put(s):
                off[a] = s
                for v in views:
                    mass[v] = {options[v][s]: t}
            old = cost(terms) if trace is not None else None
            fixed.add(a)
            trials = []
            for s in range(t):
                put(s)
                base = exchange.plan(gs, w, t, off, data)[1][2] if own else ()
                local = {p for p, lower in own if paired(lower, off, base)}
                trials.append((cost(terms, local), s, local))
            if trace is not None:
                trace.append((old, [r for r, _, _ in trials]))
            _, choice, selected = min(trials)
            put(choice)
            starts.update(selected)
    return off


def sheet(word, w, t, data=None, *, history=HISTORY):
    lead, gs, tail = split(word)
    n = (len(gs)+1)//(2*w) if w else 0
    if t < 1 or w < 2*t+6 or n < 1 or history < windows.K:
        raise ValueError('Invalid sheet dimensions')
    if data is None:
        data = exchange.masks(gs)
    off = choose(gs, w, t, n, data, history=history)
    return slide.build(lead, gs, tail, *plan(gs, w, t, off, data, history=history))


def family(gs):
    s = ''.join(str(min(q, 2)) for q in gs)
    pos = 0
    while pos < len(s):
        for size, (piece, singles) in PIECES.items():
            i, left = pos, 1
            for _ in range(1+singles):
                hit = NEXT.match(s, i)
                if not hit or hit[1] not in ('2', piece):
                    break
                left -= hit[1] == piece
                i = hit.end()
            else:
                if not left and i == pos+size:
                    pos = i
                    break
        else:
            return False
    return bool(pos)


def new_class(word):
    gs = split(word)[1]
    if family(gs):
        return True
    values = list(predictions(gs))
    return bool(values) and 10000*sum(values) >= (len(gs)+1)*len(values)


def covered(word):
    return either.covered(word) or new_class(word)


def fast(word):
    best = either.fast(word)
    if word.count('H') < 512 or passes(word, score(word, best), (3, 4)):
        return best
    return windows.improve(word, best, sheet)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, guarded.RATIO):
        return path
    return shells.exact(word)
