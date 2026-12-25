"""Extra H contacts from the second layer of detours, see LADDER_RETURNS.md."""
from fractions import Fraction as F
from math import isqrt

import aligned
from fold import score, split
from ridge_slots import allowance
import shells
import singleton_sheet
from singleton_sheet import RATIO, counts, passes, project, upper


def data(word):
    """One reading order. The outer-hole and restored-H masks share a column index."""
    reduced = project(word)
    head, lengths, tail = split(reduced)
    n = reduced.count('H')
    if not n:
        return head, [], tail, b'', b''
    plan, marks = aligned.layout(lengths, set())
    assert not marks
    holes = bytes(a == 1 for a, _, _ in plan)
    extra = bytearray(len(plan))
    start = head
    for i, (a, m, direction) in enumerate(plan):
        start += a
        if m:
            assert direction != 1
            if holes[i] and m >= 4 and word[start+1] == 'H':
                extra[i] = 1
            if holes[i+1] and m >= 3 and word[start+m-2] == 'H':
                extra[i+1] = 1
        start += m
    assert start+tail == len(word)
    return head, plan, tail, holes, bytes(extra)


def pairs(mask):
    return sum(x*y for x, y in zip(mask, mask[1:]))


def lower(info):
    """Rate estimate in contacts with a uniform sublinear loss."""
    _, plan, _, holes, extra = info
    N = len(plan)
    if not N:
        return F(0)
    B, D = sum(holes), sum(extra)
    n = 2*N-B
    a = sum(m > 0 for _, m, _ in plan)
    K = 2*B-pairs(holes)
    X = sum((1-x)*z for x, z in zip(holes, extra[1:]))
    base = 4*n+a-K-2*B+F(N, 2)
    return base+D+X+pairs(extra)+F(2*B*B-B*D+2*D*D, N)


def means(holes, extra, first, last):
    """Mean across offsets for each width, with complete lag ranges at the edges."""
    b, d = (int.from_bytes(mask, 'little') for mask in (holes, extra))
    left, right, even, odd = [0], [0], [0], [0]
    for j in range(1, 4*last+3):
        u, v = b >> (8*j), d >> (8*j)
        left.append(left[-1]+(b & u).bit_count())
        right.append(right[-1]+(d & v).bit_count())
        mix = (b & v).bit_count()+(d & u).bit_count()
        even.append(even[-1]+(0 if j % 2 else mix))
        odd.append(odd[-1]+(mix if j % 2 else 0))
    for w in range(first, last+1):
        same = 0
        for k, table in enumerate((left, right), 1):
            same += table[4*w+k]-table[k-1]-table[2*w+k]+table[2*w+k-1]
        cross = even[2*w]+odd[4*w+1]-odd[2*w+1]
        yield F(2*same-cross, 4*w), w


def proxy(holes, extra, w, t):
    """Signed number of interplane corrections in the extended lag ranges."""
    N = len(holes)
    total = 0
    for i, hole in enumerate(holes):
        if not hole:
            continue
        phase, k = divmod((i+t) % (4*w), w)
        q = i-2*k+(2*w-2 if phase % 2 else 4*w-1)
        if q+1 < N:
            total += holes[q+1]
        if q+2 < N:
            total += holes[q+2]
            total -= extra[q+2] if phase in (0, 3) else extra[i]*holes[q+2]
        if extra[i]:
            if q+2 < N:
                total += extra[q+2]
            if q+3 < N:
                total += extra[q+3]
    return total


def placement(holes, extra):
    n = 2*len(holes)-sum(holes)
    assert n >= 64
    first, last = max(4, n.bit_length()), isqrt(n)
    assert first <= last
    mean, w = max(means(holes, extra, first, last))
    val, t = max((proxy(holes, extra, w, t), t) for t in range(4*w))
    assert val >= mean
    return w, t


def build(info):
    head, plan, tail, holes, extra = info
    w, t = placement(holes, extra)
    return aligned.build(head, plan, tail, w, t)


def exceptions(gaps):
    """Groups without a final single-P gap preceded by a positive gap."""
    return sum(m > 0 and (i+1 == len(gaps) or not gaps[i+1])
               and (m != 1 or not i or not gaps[i-1]) for i, m in enumerate(gaps))


def margin(word):
    h, g, r, ell, y = counts(word)
    gaps = split(word)[1]
    e = min(exceptions(gaps), exceptions(gaps[::-1]))
    return 208*h-1423*g+2027*r-243*(g-ell)-1484*y-1008*e


def new_class(word):
    h, g, r, ell, _ = counts(word)
    if not h:
        return False
    if 100*margin(word) >= h:
        return True
    bound = 20*h-2*g-3*(r+ell)-allowance(g, r, ell)
    value = max(lower(data(seq)) for seq in (word, word[::-1]))
    return 10**6*(16*value-3*bound) >= 16*h


def covered(word):
    return new_class(word) or singleton_sheet.covered(word)


def improve(word, path):
    if project(word).count('H') < 64:
        return path
    candidates = (path, build(data(word)), build(data(word[::-1]))[::-1])
    return max(candidates, key=lambda walk: score(word, walk))


def fast(word):
    path = singleton_sheet.fast(word)
    if new_class(word) and not passes(word, score(word, path), (3, 4)):
        return improve(word, path)
    return path


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
