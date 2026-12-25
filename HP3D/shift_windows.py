"""Price overlapping windows of translated CROSSING levels by cyclic reflection."""

from collections import Counter
from functools import cache
from fractions import Fraction

import crossing_shifts as old
from fold import score, split
from crossing_shifts import RATIO, passes, upper
import shells
from row_offsets import width


def record(a, b, p):
    wa, wb = width(a.label), width(b.label)
    origin = old.between(a.sites, b.sites, 0)
    count = b.indices[0]-a.indices[-1]-1
    dx = p*(wb-wa)

    def change(d):
        if d == 0:
            return 0
        if a.owner == b.owner or not -count-1 <= dx+d <= count:
            return None
        return old.between(a.sites, b.sites, d)-origin
    return wa, wb, tuple(change(d) for d in range(-4, 5))


def records(rows):
    frozen = (width(rows[-1].label), width(rows[0].label), (None,)*4+(0,)+(None,)*4)
    return [frozen]+[record(a, b, i % 2) for i, (a, b) in enumerate(zip(rows, rows[1:]), 1)]


@cache
def base(w, v, x, same):
    lo = 3+x-v
    def count(k):
        return max(0, min(w-1, 2+x+k)-max(0, lo+k)+1)
    return count(0)+(count(1) if same else 0)


@cache
def transitions(A, B, s):
    """Best cross displacement at each possible final offset."""
    _, w, left = A
    c, v, right = B
    table = {}
    for x in range(-2, 3):
        a = left[4+s-x]
        if a is None:
            continue
        for t in range(-2, 3):
            b = right[4+t-x]
            if b is None:
                continue
            gain = a+b+base(w, v, x, False)-3+base(w, c, t, True)-w-c+1
            if t not in table or gain > table[t][0]:
                table[t] = gain, x
    return tuple((t, v, x) for t, (v, x) in table.items())


def plan(first, second, trace=False):
    values = {0: 0}
    history = []
    for a, b in zip(first, reversed(second)):
        result, pred = {}, {}
        for s, v in values.items():
            for t, u, x in transitions(a, b, s):
                if t not in result or v+u > result[t]:
                    result[t], pred[t] = v+u, (s, x)
        if trace:
            history.append(pred)
        values = result
    if not trace:
        return values[0]
    steps = []
    t = 0
    for pred in reversed(history):
        s, x = pred[t]
        steps.append((s-x, t-x))
        t = s
    return values[0], steps[::-1]


@cache
def gain(first, second):
    return plan(first, second)


def windows(rows, length):
    n = len(rows)//2
    if length <= 0 or not n:
        raise ValueError('Need positive length and at least two rows')
    codes = records(rows[:2*n])
    return [tuple(codes[(j+t) % (2*n)] for t in range(length)) for j in range(2*n)]


def mean(data):
    length = len(data[0])
    counts = [Counter(data[p::2]) for p in (0, 1)]
    return Fraction(sum(gain(a, b)*u*v for p in (0, 1)
                        for a, u in counts[p].items()
                        for b, v in counts[(p+length) % 2].items()), len(data)*length)


def select(data):
    n = len(data)//2
    length = len(data[0])

    def at(i, k):
        return data[(2*k-length-i) % (2*n)]

    def subtotal(l, r):
        total = 0
        for p in (0, 1):
            c = Counter(at(p, k) for k in range(l, r))
            for i in range(p, 2*n, 2):
                total += sum(u*gain(data[i], b) for b, u in c.items() if u)
                c[at(i, r-1)] -= 1
                c[at(i, l-1)] += 1
        return total

    lo, hi = 1, n+1
    while hi-lo > 1:
        m = (lo+hi)//2
        if subtotal(lo, m)*(hi-m) >= subtotal(m, hi)*(m-lo):
            hi = m
        else:
            lo = m
    return lo


def assign(first, second):
    length = len(first)
    offsets = [(0, 0)]*(length+4)
    if length < 7:
        return 0, offsets
    # All transitions indexed 3 through length-4 are intact on both sides.
    A, B = records(first)[3:-3], records(second)[3:-3]
    v, path = plan(A, B, True)
    x = y = 0
    for j, (u, w) in enumerate(path, 5):
        x, y = x+u, y+w
        offsets[j] = x, y
    assert x == y
    for i in range(length-1, length+4):
        offsets[i] = x, y
    return v+sum(r.value for part in (first, second) for r in part[3:-3]), offsets


def direct(word, length=2, plan0=None):
    _, rows, deduction = old.prepare(word, plan0)
    n = len(rows)//2
    if length < 1:
        raise ValueError('Use a positive window length')
    if not n:
        return old.realization(word, rows, deduction, n)
    length = min(length, n)
    k = select(windows(rows, length))
    return max((old.realization(word, rows, deduction, t, assign=assign)
                for t in sorted({k, n})), key=lambda item: score(word, item[1]))


MOVES = ((0, 0), (0, -1), (-1, 0), (0, 0), (0, 0),
         (0, -1), (-1, 0), (0, 0), (-1, -1), (0, -1),
         (-1, 0), (0, 0), (0, 0), (-1, -1), (-1, -1),
         (0, 0), (0, 0), (0, -1), (-1, 0), (-1, -1))


def accepts(bits):
    if len(bits) != 93:
        return False
    p = 0
    for n, masks, _ in old.catalogue():
        if int(bits[p:p+n-1][::-1], 2) not in masks:
            return False
        p += n
    return True


def match(word):
    gaps = split(word)[1]
    flags = ''.join('1' if x else '0' for x in gaps)
    weight = 22*flags.count('1')+9*('0'+flags).count('01')+9*sum(x >= 2 for x in gaps)
    for rev, seq in enumerate((flags, flags[::-1])):
        for start in range(min(93, len(seq)-92)):
            n = (len(seq)-start)//93
            if weight >= 1149*n and all(accepts(seq[i:i+93])
                                        for i in range(start, start+93*n, 93)):
                return bool(rev), start, n
    return None


def layout(word, offset, n):
    if n < 4:
        raise ValueError('Need four packets')
    kept = [i for i, c in enumerate(word) if c == 'H'][offset:offset+93*n]
    rows, _ = old.expand(word, old.CYCLE*n, kept, registered=False)
    m = (n-2)//2
    i, j, v = 20, 20+20*m, 20*(n-1)+8
    u = v-20*m
    mid = [old.flat(kept[p:p+3]) for p in range(93*(m+1), 93*(m+1)+9, 3)]
    selected = ([old.flat(kept[48:51])]+rows[i-1:j]+mid+rows[u-1:v]
                +[old.flat(rows[v].indices[:3])])
    off = [(0, 0)]*2
    x = y = 0
    for a, b in MOVES*m:
        x, y = x+a, y+b
        off.append((x, y))
    assert x == y
    return selected, off+[(x, y)]*2


def blocks(word, data):
    rev, offset, n = data
    src = word[::-1] if rev else word
    rows, offsets = layout(src, offset, n)
    strip = old.assemble(rows, None, offsets=offsets)
    before, after = rows[0].indices[0], len(word)-1-rows[-1].indices[-1]
    path = old.side_ports.arms(strip, before, after)
    return path[::-1] if rev else path


def block(word, w, t, length=2):
    return max((old.block(word, w, t), direct(word, length)[1]),
               key=lambda path: score(word, path))


def covered(word):
    return match(word) is not None or old.covered(word)


def fast(word):
    data = match(word)
    if data is not None and data[2] >= 4:
        path = blocks(word, data)
        if passes(word, score(word, path), (3, 4)):
            return path
        return max((path, old.fast(word)), key=lambda w: score(word, w))
    return old.fast(word)


def solve(word):
    path = fast(word)
    val = score(word, path)
    if passes(word, val, (3, 4)) or (not covered(word) and passes(word, val, RATIO)):
        return path
    return shells.exact(word)
