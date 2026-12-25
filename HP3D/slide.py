"""Independent offsets on the rows of a two-face FCC fold. See SLIDE.md."""

from itertools import accumulate
from math import isqrt

import borrow
import drift
import elbow
from fold import gap, move, score, split
from scales import join


def row(y, z):
    return 2*z+(y ^ (z % 2))


def index(y, z, X, w):
    """Gap index at entrance abscissa X when the offset is zero."""
    if row(y, z) % 2:
        return 2*w*(z+1)-1-X-y
    return 2*w*z+X-1+y


def stations(m, w, offsets):
    """Solve each turn or seam separately, leaving terminal rows open."""
    start = -offsets[0]
    path = []
    for z in range(len(offsets)//2):
        f, r = offsets[2*z:2*z+2]
        y = z % 2
        total = 2*w-2+r-f
        delta = (2*y-1)*(total % 2)
        end = (total-delta)//2
        path.extend((x, y, z) for x in range(start, end+1))
        if 2*z+2 == len(offsets):
            left = 2*w*(z+1)-m+r
        else:
            total = r-offsets[2*z+2]
            left = (total+1)//2
            start = total-left
        path.extend((x, 1-y, z) for x in range(end+delta, left-1, -1))
    assert len(path) == m
    return path


def masks(gs):
    """Store all masks in original sequence order, separately for each parity."""
    data = []
    for q in (1, -1):
        d, u, _, shifts = elbow.prepare(gs[::q])
        u.pop()  # no terminal guard in this construction
        shifts = [q*a for a in shifts[::q]]
        d, u = d[::q], u[::q]
        # D, M, DD, MM, D followed by long, first D, first D followed by single
        def at(i):
            prev = 0 <= i-q < len(gs) and d[i-q]
            after = 0 <= i+q < len(gs)
            first = d[i] and not prev
            return (d[i], u[i], d[i] and after and d[i+q],
                    u[i] and after and u[i+q], d[i] and after and gs[i+q] >= 2,
                    first, first and after and gs[i+q] == 1)
        bits = tuple(map(bytearray, zip(*(at(i) for i in range(len(gs))))))
        data.append((bits, shifts))
    return data


def band(w, t):
    return range(t+2, w-t-2)


def terms(w, t, N):
    """Twice the interior loss estimate. Each factor uses a distinct row."""
    xs = band(w, t)
    def var(y, z, X, k):
        return row(y, z), k, index(y, z, X, w)
    for y in (0, 1):
        step = 1-2*y
        for z in range(N):
            j = z+step
            if not 0 <= j < N:
                continue
            for X in xs:
                a = var(y, z, X, 0)
                b = var(y, j, X, 1)
                yield 14, (a, b)
                yield 4, (var(y, z, X, 4), b)
                if X+step in xs:
                    yield -9, (var(y, z, X, 2), var(y, j, X, 3))
                if 0 <= j+step < N:
                    c = var(y, j+step, X, 1)
                    for k in (5, 6):
                        yield -2, (var(y, z, X, k), var(y, j, X, k), c)
                if not y:
                    for Y, l in ((X, z), (X-1, z), (X, z-1)):
                        if Y in xs and l >= 1:
                            yield -2, (var(0, z, X, 5), b, var(1, l, Y, 5),
                                       var(1, l-1, Y, 1))


def choose(data, w, t, N, objective=terms, arity=4):
    """Minimize the conditional expectation one offset at a time."""
    by_row = [[] for _ in range(2*N)]
    for coeff, variables in objective(w, t, N):
        for a, k, i in variables:
            others = [v for v in variables if v[0] != a]
            by_row[a].append((coeff*t**(arity-len(variables)), k, i, others))
    sums = [[list(accumulate(bits, initial=0)) for bits in group] for group, _ in data]
    offsets = []
    for a, items in enumerate(by_row):
        costs = [0]*t
        for coeff, k, i, others in items:
            for b, l, j in others:
                if b < a:
                    coeff *= t*data[b//2 % 2][0][l][j+offsets[b]]
                else:
                    p = sums[b//2 % 2][l]
                    coeff *= p[j+t]-p[j]
            if coeff:
                bits = data[a//2 % 2][0][k]
                for s in range(t):
                    costs[s] += coeff*bits[i+s]
        offsets.append(min(range(t), key=costs.__getitem__))
    return offsets


def assign(gs, points, data, bypassed=()):
    """Reserve horizontal slots first, then try unused transverse slots."""
    slots, spare, taken = {}, {}, set()
    waiting = []
    for i, (a, b) in enumerate(zip(points, points[1:])):
        if a[1:] != b[1:]:
            continue
        x, y, z = a
        u, s = 2*y-1, b[0]-x
        q = -s*u
        A = (x+int(s > 0)-y, y+u, z)
        slots[i] = A
        (d, used, *_), shifts = data[z % 2]
        if used[i]:
            taken.add(A)
        if shifts[i]:
            spare[i] = move(A, (s*shifts[i], 0, 0)), shifts[i] < 0
            taken.add(spare[i][0])
        if d[i]:
            if not 0 <= i+q < len(gs) or points[i+q+(q > 0)][1:] != a[1:]:
                spare[i] = move(A, (-u, 0, 0)), q < 0
                taken.add(spare[i][0])
            else:
                assert gs[i+q] > 0
                waiting.append((i, q, u))
    missed = []
    for i, q, u in waiting:
        transverse = move(slots[i], (0, 0, -u))
        if transverse in taken:
            if i not in bypassed:
                missed.append((i, q))
        else:
            spare[i] = transverse, q < 0
            taken.add(transverse)
    covered, pairs = set(), set()
    for i, q in sorted(missed, key=lambda p: p[0]*p[1]):
        if i not in covered:
            assert i+q not in covered
            pairs.add(min(i, i+q))
            covered.update((i, i+q))
    return slots, spare, pairs


def build(head, gs, tail, points, plan, special=None):
    slots, spare, pairs = plan
    x, y, z = points[0]
    path = [(x, y, z-i) for i in range(head, -1, -1)]
    i = 0
    while i < len(gs):
        if i not in slots:
            path.extend(drift.route(points[i], points[i+1], gs[i]))
            i += 1
        elif special and i in special:
            path.extend(special[i])
            i += 1
        else:
            u = 2*points[i][1]-1
            a, v = slots[i], (0, u, 0)
            if i in pairs:
                m, n = gs[i:i+2]
                b, mid = slots[i+1], points[i+1]
                if m == 1:
                    path.append(mid)
                path.extend(gap(m+1+n-(1 in (m, n)), a, a, b, v))
                if n == 1:
                    path.append(mid)
                i += 2
            else:
                b, first = spare.get(i, (a, False))
                path.extend(gap(gs[i], a, b if first else a, a if first else b, v))
                i += 1
        path.append(points[i])
    x, y, z = points[-1]
    return path+[(x, y, z+i+1) for i in range(tail)]


def slide(word, w, t):
    head, gs, tail = split(word)
    m = len(gs)+1
    if w < 2*t+6 or t < 1 or m < 2*w:
        raise ValueError('Need t >= 1, w >= 2t+6 and at least 2w H sites')
    data = masks(gs)
    offsets = choose(data, w, t, m//(2*w))
    points = stations(m, w, offsets)
    return build(head, gs, tail, points, assign(gs, points, data))


def solve(word):
    best = borrow.solve(word)
    indices = [i for i, x in enumerate(word) if x == 'H']
    if len(indices) >= 48:
        w = max(10, isqrt(len(indices)))
        direct = slide(word, w, w//5)
        best = max((best, direct), key=lambda p: score(word, p))
    K = max(1, (len(indices)-1).bit_length())
    a = (K-1).bit_length()
    B = 128
    while B <= len(indices):
        w = B >> max(3, a//2)
        t = max(1, min(B >> a, w//4))
        if w >= 2*t+6:
            def block(s):
                return max((borrow.block(s), slide(s, w, t)), key=lambda p: score(s, p))
            other = join(word, indices, B, block)
            best = max((best, other), key=lambda p: score(word, p))
        B *= 2
    return best


if __name__ == '__main__':
    import sys
    word = sys.argv[1]
    path = solve(word)
    print(score(word, path), path)
