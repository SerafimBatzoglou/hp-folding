"""Recover every shared edge of the two deletion masks. See REBATE.md."""

from fractions import Fraction
from math import isqrt

from aligned import build, layout, profile, reference, stations
from fold import STEPS, move, score, split
from scales import FOLDS, join, solve as previous, upright
from thick import level


def means(holes, marks, cost, limit):
    """Return exact offset means of E + restored nonhorizontal edges - cut loss."""
    n = len(holes)
    h, m = (int.from_bytes(a, 'little') for a in (holes, marks))
    outer, base, even, odd = [0], [0], [0], [0]
    for k in range(1, 4 * limit):
        a, b = h >> (8 * k), m >> (8 * k)
        outer.append(outer[-1] + (h & a).bit_count())
        base.append(base[-1] + (m & b).bit_count())
        mixed = (h & b).bit_count() + (m & a).bit_count()
        even.append(even[-1] + (mixed if k % 2 == 0 else 0))
        odd.append(odd[-1] + (mixed if k % 2 else 0))
    for w in range(4, limit + 1):
        a = outer[4*w-2] - outer[2*w+1] + outer[2*w-1]
        b = base[4*w-1] + base[2*w-1] + (w-1) * (base[2*w] - base[2*w-1])
        c = odd[2*w-1] + even[4*w-1] - even[2*w]
        full = (42*n+24)*w - 28*n - 48*w*w + 12
        yield Fraction(full + 2*(a+b) + c - 4*cost, 4*w), w


def offsets(holes, marks, costs, w):
    """Score by probing neighbors of deleted sites outside their own row."""
    n, period = len(holes), 4*w
    where = {level(w, i, j): (i, j) for i in range(2*period) for j in (0, 1)}
    masks = (marks, holes)
    links = []
    for j in (0, 1):
        row = []
        for i in range(period):
            a = level(w, i, j)
            row.append([(q-i, masks[b]) for u in STEPS
                        for q, b in [where.get(move(a, u), (-1, 0))]
                        if q // w > i // w])
        links.append(row)
    deleted = [(i, links[j]) for j, mask in enumerate(masks) for i, flag in enumerate(mask) if flag]
    cut = [sum(costs[i::w]) for i in range(w)]
    for t, value in enumerate(reference(n, w)):
        saved = sum(mask[i+k] for i, table in deleted for k, mask in table[(t+i) % period]
                    if i+k < n)
        yield value + saved - cut[-t % w], t


def placement(plan, marked, h):
    holes, costs = profile(plan, marked)
    n = len(plan)
    marks = bytes(i in marked for i in range(n))
    mean, w = max(means(holes, marks, sum(costs), min(n//4, isqrt(h))))
    best, t = max(offsets(holes, marks, costs, w))
    assert best >= mean
    return w, t


def rebate(word):
    head, gs, tail = split(word)
    h = len(gs) + 1
    if h < 64:
        raise ValueError('Use earlier candidates below 64 H residues')
    lengths, mark = stations(gs)
    paths = []
    for rev in (False, True):
        plan, marked = layout(lengths, mark)
        w, t = placement(plan, marked, h)
        paths.append(build(tail, plan, head, w, t)[::-1] if rev else build(head, plan, tail, w, t))
        lengths.reverse()
        mark = {len(lengths) - i for i in mark}
    return max(paths, key=lambda path: score(word, path))


def block(word):
    return upright(max((f(word) for f in (*FOLDS, rebate)), key=lambda path: score(word, path)))


def solve(word):
    best = previous(word)
    indices = [i for i, x in enumerate(word) if x == 'H']
    if len(indices) >= 64:
        best = max((best, rebate(word)), key=lambda path: score(word, path))
    size = 128
    while size <= len(indices):
        best = max((best, join(word, indices, size, block)), key=lambda path: score(word, path))
        size *= 2
    return best


if __name__ == '__main__':
    import sys

    s = sys.argv[1]
    path = solve(s)
    print(score(s, path), path)
