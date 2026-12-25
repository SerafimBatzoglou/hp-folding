"""Average slab widths and row starts, then use one deterministic walk. See RIPPLE.md."""

from math import isqrt
from re import finditer

import contour
from fold import gap, move, score
import guarded
import horizon
import linked_sheet
from overlap import passes
import shells
import vacancy

WEIGHTS = {2: 6196, 3: 2420, 4: 543, 6: 744, 7: 97}
PRICE = (4360201, 1301582, 1000000)


def decision(k, m):
    """16 times reward, tiles, shortened outer ends, inner holes, raised outer ends."""
    if m < 2:
        return (0,)*5
    t, d = divmod(m, 2*k)
    best = (0,)*5
    gamma = int(k <= 3)
    if t:
        r = min(2*t-2, d)
        value = (10*k-3)*t+1-gamma+max(0, 2*r-1)
        best = max(best, (16*value-t, t, 0, 0, r))
    if d:
        t += 1
        for q in (0, min(2*t, 2*k-d)):
            e = 2*k-d-q
            f = k-int(q > 0)
            if e and (e > f or f < 2):
                continue
            bonus = 1 if q == 2*t else 0 if q % 2 else -1
            value = ((10*k-3)*t+1-8*q+max(0, q-1)-11*e+max(0, 2*e-3)
                     + gamma*bonus)
            best = max(best, (16*value+8*q-t, t, q, e, 0))
    return best


def plans(word, k):
    """Yield the letter offset, tile offset and decision for each active run."""
    offset = 0
    for run in finditer('H+', word):
        _, t, q, e, r = decision(k, run.end()-run.start())
        if t:
            yield run.start(), offset, t, q, e, r
            offset += t


def missing(runs, n):
    """Indices on each face, counted from the crossing. n is the tiles per face."""
    total = runs[-1][1]+runs[-1][2]
    left, right = set(), set()
    for _, offset, t, q, _, _ in runs:
        first = 2*offset+int(q % 2 == 0 and q < 2*t)
        for i in range(first, first+q):
            if i < 2*n:
                left.add(2*n-1-i)
            elif i >= 2*(total-n):
                right.add(i-2*(total-n))
    return left, right


def hits(marks, w, start, dz=-1):
    """Pairs of vacancies across rows, excluding consecutive columns."""
    count = 0
    for i in marks:
        row, col = divmod(start+i, w)
        d = 2*(w-col)-1
        if d > 1:
            count += i+d in marks
        skew = d+(-dz if row % 2 else dz)
        if 1 < skew < 2*w:
            count += i+skew in marks
    return count


def choose(n, faces, W, least):
    """Stop at the first layout reaching the guaranteed average after exclusions."""
    q = sum(map(len, faces))
    den = W*(W+1)*(2*n+2*W-1)
    num = W**2*q*q-(3*q*W+2*q*least*(least-1))*(2*n+2*W-1)
    for w in range(W, least-1, -1):
        for start in range(2*w):
            if num <= 0 or den*sum(hits(face, w, start) for face in faces) >= num:
                return w, start
    raise AssertionError('No width attains the lower bound')


def location(i, w, start, dz=-1):
    row, j = divmod(i+start, w)
    return (w-1-j if row % 2 else j), dz*row


def pieces(runs, k, n, w, start, *, clear=False, ends=False, dz=-1, shifts=None):
    """Timed tile paths, including just two columns from the crossing tiles."""
    total = runs[-1][1]+runs[-1][2]
    x0, z0 = location(0, w, start, dz)
    out = 1 if start >= w else -1
    cross = x0+out, z0

    def site(i):
        if i < 2*n:
            return location(2*n-1-i, w, start, dz)
        if i >= 2*(total-n):
            return location(i-2*(total-n), w, start, dz)
        return cross

    def left_high(j):
        # On the outer join after tile j, which endpoint permits a lone rise?
        if n <= j < total-n-1:
            return True  # unused inside the crossing
        side = -1 if j < n else 1
        return sum(site(2*j+2))-sum(site(2*j+1)) == side

    for first, off, t, q, e, r in runs:
        depth = [k]*(2*t)
        cut = int(q % 2 == 0 and q < 2*t)
        if ends and cut and q:
            # Two odd blocks of shortened columns, one touching each end.
            for i in range(q-1):
                depth[i] -= 1
            depth[-1] -= 1
        else:
            for i in range(cut, cut+q):
                depth[i] -= 1
        if r:
            pairs, single = divmod(r, 2)
            # Optionally leave two internal joins clear for the exterior paths.
            shift = int(clear and t >= 3+pairs+single)
            before = single and not left_high(off+shift)
            lo = 1+2*(before+shift)
            for i in range(lo, lo+2*pairs):
                depth[i] += 1
            if single:
                j = shift+(0 if before else pairs)
                depth[2*j+(1 if left_high(off+j) else 2)] += 1
        for u in range(t):
            j = off+u
            a, b = depth[2*u:2*u+2]
            holes = e if u == t-1 else 0
            if shifts and j in shifts:
                assert t == 1 and holes == 1 and a == b == k-1 and k >= 3
                a -= shifts[j] == 0
                b -= shifts[j] == 1
                holes = 0
            end = first+a+b-holes
            if j == n:
                yield first, [(cross[0], y, z0) for y in range(1-a, 1)]
            elif j == total-n-1:
                yield end-b, [(cross[0], y, z0) for y in range(1, b+1)]
            elif j < n or j >= total-n:
                side = -1 if j < n else 1
                base = int(side > 0)
                x, z = site(2*j)
                X, Z = site(2*j+1)
                take = a
                if holes:
                    assert a == b
                    take = (a+b-holes+int(X-x+Z-z != side))//2
                path = [(x, base+side*i, z) for i in range(a-1, a-1-take, -1)]
                path.extend((X, base+side*i, Z) for i in range(holes+take-a, b))
                yield first, path
            first = end


def pack(word, k, runs, n, w, start, local, *, clear=False, ends=False, dz=-1, shifts=None):
    """Use the actual row step at every turn. For dz=1 a local exit ends at minimum z."""
    assert dz in (-1, 1)
    if n < 1:
        return [(0, 0, j) for j in range(len(word))]
    path = []
    for first, part in pieces(runs, k, n, w, start, clear=clear, ends=ends, dz=dz,
                              shifts=shifts):
        assert len(path) <= first
        if not path:
            x, y, z = part[0]
            path.extend((x, y, z-dz*j) for j in range(-first, 0))
        elif len(path) < first:
            a, b, count = path[-1], part[0], first-len(path)
            if a[1] == 0 and b[1] == 1 and a[::2] == b[::2]:
                step = (1 if start >= w else -1, 0, 0)
                lo, hi = move(a, step), move(b, step)
                path.extend(gap(count, lo if step[0] > 0 else hi, lo, hi, step))
            else:
                path.extend(contour.route(a, b, count))
        path.extend(part)
    x, y, z = path[-1]
    if local:
        # Leave in the direction of the bottom sweep. Pass the crossing at y >= 2.
        dx = -1 if z % 2 else 1
        end = w+1 if dx > 0 else -2
        path.extend((j, y, z) for j in range(x+dx, end+dx, dx))
        x = end
        if y == 1:
            y = 2
            path.append((x, y, z))
        assert len(path)+abs(location(0, w, start, dz)[1]-z) <= len(word)
    step = -dz if local else dz
    path.extend((x, y, z+step*j) for j in range(1, len(word)-len(path)+1))
    return path


def slab(word, k, local=False):
    if k != 5 and k not in WEIGHTS:
        raise ValueError('Unsupported depth')
    h = word.count('H')
    W = 1+isqrt(h//(4*k))
    least = isqrt(W) if local else 1
    reserve = W+4+h//(2*least) if local else 0
    runs = list(plans(word[:max(0, len(word)-reserve)], k))
    total = runs[-1][1]+runs[-1][2] if runs else 0
    n = (total-2)//2
    if n < 1:
        return [(0, 0, j) for j in range(len(word))]
    w, start = choose(n, missing(runs, n), W, least)
    return pack(word, k, runs, n, w, start, local)


def direct(word, w=None, t=None):
    return max((slab(word, k) for k in WEIGHTS), key=lambda p: score(word, p))


def block(word, w, t):
    options = [linked_sheet.block(word, w, t)]
    options.extend(slab(word, k, True) for k in WEIGHTS)
    return max(options, key=lambda p: score(word, p))


def new_class(word):
    h, g, _, _ = contour.shelf.stats(word)
    return 125*g <= 19*h


def covered(word):
    return new_class(word) or horizon.covered(word)


def fast(word):
    path = horizon.fast(word)
    if not new_class(word) or passes(word, score(word, path), (3, 4)):
        return path
    return vacancy.improve(word, path, direct, block)


def solve(word):
    """All lengths. The exact bounded-H branch can be prohibitively expensive."""
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)):
        return path
    if not covered(word) and passes(word, value, guarded.RATIO):
        return path
    return shells.exact(word)
