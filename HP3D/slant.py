"""Finite three-quarter bounds by shifting planes. See SLANT.md."""

from fractions import Fraction
from math import isqrt

from aligned import build, layout, profile, repair, stations
from fold import STEPS, gap, move, score, split
from rebate import solve as previous
from thick import level


def site(w, i, j, shift):
    x, y, z = level(w, i, j)
    return x-shift*z, y, z


def rise(m, i, w, extra):
    """Construct in physical coordinates, then undo the shift for aligned.build."""
    assert m > 0 and i % (2*w) == 0
    step = (-1, 0, 0)
    a = site(w, i-1, 0, 1)
    b = site(w, i, 0, 1)
    start, end = [], []
    if extra:
        a = move(a, step)
        b = move(b, step)
        start, end = [a], [b]
        m -= 1
    left = move(a, step)
    middle = gap(m, left, left, move(b, step), step)
    return [(x+z, y, z) for x, y, z in start + middle + end]


def means(holes, marks, cost, limit):
    """Means over offsets at each width and slope. Ignore the constant deletion cost."""
    n = len(holes)
    h, p = (int.from_bytes(a, 'little') for a in (holes, marks))
    b, d, even, odd = [0], [0], [0], [0]
    for k in range(1, 4*limit):
        a, v = h >> (8*k), p >> (8*k)
        b.append(b[-1] + (a & h).bit_count())
        d.append(d[-1] + (v & p).bit_count())
        mixed = (v & h).bit_count() + (a & p).bit_count()
        even.append(even[-1] + (mixed if k % 2 == 0 else 0))
        odd.append(odd[-1] + (mixed if k % 2 else 0))
    for w in range(4, limit+1):
        j = 2*w
        full = (42*w-28)*n - 48*w*w + 24*w + 12 - 4*cost
        pp = 2*(d[2*j-1] + d[j-1])
        bb = b[2*j-2] - (b[j+1]-b[j-1])
        cross = odd[j-1] + even[2*j-1] - even[j]
        extra = 2*(w-1)*(d[j]-d[j-1])
        yield Fraction(full + 2*bb + pp + extra + cross, 4*w), w, 0
        bb = b[2*j-1] - b[1] - (b[j]-b[j-2])
        cross = even[j-1] + odd[2*j-1] - odd[j]
        extra = (w-1)*(d[j+1]-d[j]+d[j-1]-d[j-2]) - 2*(d[j]-d[j-1])
        yield Fraction(full - 2*n - 8*w + 2*bb + pp + extra + cross, 4*w), w, 1


def offsets(plan, marked, w, shift):
    """Count H edges before the repairs, subtracting seven per possible repair."""
    n, period = len(plan), 4*w
    where = {site(w, i, j, shift): (i, j) for i in range(2*period) for j in (0, 1)}
    masks = (bytes(i not in marked for i in range(n)), bytes(k == 2 for k, _, _ in plan))
    links = []
    for j in (0, 1):
        table = []
        for i in range(period):
            a = site(w, i, j, shift)
            table.append([(q-i, masks[k]) for u in STEPS
                          for q, k in [where.get(move(a, u), (-1, 0))]
                          if (q, k) > (i, j)])
        links.append(table)
    occupied = [(i, links[j]) for j in (0, 1) for i, flag in enumerate(masks[j]) if flag]
    cut = [0]*w
    for i in range(1, n-1):
        if repair(plan, i):
            cut[-i % w] += 7
    for t in range(period):
        count = sum(mask[i+k] for i, table in occupied for k, mask in table[(t+i) % period]
                    if i+k < n)
        yield count - cut[t % w], t


def placement(plan, marked, h):
    n = len(plan)
    holes, costs = profile(plan, marked)
    marks = bytes(i in marked for i in range(n))
    _, w, shift = max(means(holes, marks, sum(costs), min(n//4, isqrt(3*h))))
    _, t = max(offsets(plan, marked, w, shift))
    return w, t, rise if shift else None


def slant(word):
    head, gs, tail = split(word)
    h = len(gs)+1
    if h < 64:
        raise ValueError('Use earlier candidates below 64 H residues')
    lengths, mark = stations(gs)
    paths = []
    for rev in (False, True):
        plan, marked = layout(lengths, mark)
        args = placement(plan, marked, h)
        paths.append(build(tail, plan, head, *args)[::-1] if rev else build(head, plan, tail, *args))
        lengths.reverse()
        mark = {len(lengths)-i for i in mark}
    return max(paths, key=lambda path: score(word, path))


def solve(word):
    best = previous(word)
    if word.count('H') >= 64:
        best = max((best, slant(word)), key=lambda path: score(word, path))
    return best


if __name__ == '__main__':
    import sys

    s = sys.argv[1]
    path = solve(s)
    print(score(s, path), path)
