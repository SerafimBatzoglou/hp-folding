"""Tilt transverse ladders and concatenate folds on intervals. See SCALES.md."""

from fractions import Fraction
from math import isqrt
from aligned import aligned
from bypass import masks, match, build, solve as previous
from drift import drift
from fold import gap, move, diff, split, score
from pivot import counts, shared
from special import site
from transverse import across


def oblique(a, k, w):
    row, j = across(a, k, w)
    # The opposite row runs in the other direction. Keep the face but
    # shift the target entrance by -1 on y=0 or +1 on y=1.
    return row, j + 1 - 2 * ((a // 2) % 2)


def diagonal(a, k, w, slot):
    x, y, z = site(a * w + k, w)
    s = 1 - 2 * (a % 2)
    u = 2 * y - 1
    common = (x + int(s > 0) - y, y + u, z)
    outward = (-u, u, 0)
    if slot is None:
        return common, common, common, outward
    if slot[0] == a:
        step = slot[1] - k
        spare = move(common, (s * step, 0, 0))
        first = step < 0
    else:
        assert slot == oblique(a, k, w)
        spare = move(common, (u, 0, -u))
        first = s != u
    return (common, spare, common, outward) if first else (common, common, spare, outward)


def pair(m, i, w):
    a, k = divmod(i, w)
    p, _, _, u = diagonal(a, k, w, None)
    q = diagonal(a, k + 1, w, None)[0]
    return gap(m, p, p, q, u)


def means(need, used):
    """All widths. Upper bound the conflicts by including the omitted lags."""
    h = len(need) + 1
    a, b = (int.from_bytes(x, 'little') for x in (need, used))
    hits = 0
    for lag in range(1, h):
        hits += (a & (b >> (8 * lag))).bit_count() + (b & (a >> (8 * lag))).bit_count()
        if lag % 4 == 3 and lag >= 7:
            w = (lag + 1) // 4
            mean = Fraction(4 * ((9 * w - 5) * h - 12 * w * w + 3 * w + 2) - 9 * hits, 8 * w)
            yield mean, w


def collisions(requests, used, w, t, target):
    value = 0
    for i in requests:
        a, k = divmod(t + i, w)
        if k == w - 1:
            continue
        row, j = target(a, k, w)
        q = row * w + j - t
        if 0 <= q < len(used):
            value += used[q]
    return value


def plan(gs):
    h = len(gs) + 1
    if h < 8:
        raise ValueError('Use the earlier walks below eight H residues')
    need, used = masks(gs)
    mean, w = max(means(need, used))
    requests = [i for i, x in enumerate(need) if x]
    exact = w <= isqrt(h)
    best = -10 * h
    for e, t in counts(bytearray([1]) * h, w):
        if e <= best:
            continue
        for tilted, target in enumerate((across, oblique)):
            if exact:
                slots, missed = match(gs, w, t, target)
                cost = len(missed)
            else:
                cost = collisions(requests, used, w, t, target)
            v = e - 9 * cost
            if v > best:
                best = v
                choice = (t, tilted)
                if exact:
                    assignment = (slots, missed)
    t, tilted = choice
    if not exact:
        assignment = match(gs, w, t, oblique if tilted else across)
    assert best >= mean
    return best, (w, t, tilted, *assignment)


def tilted_sheet(s):
    head, gs, tail = split(s)
    _, (w, t, tilted, slots, missed) = plan(gs)
    extra = (diagonal, pair) if tilted else ()
    return build(head, gs, tail, w, t, slots, missed, *extra)


def upright(walk):
    # Reverse-direction ALIGNED may descend. Central inversion preserves steps.
    if walk[0][2] > walk[-1][2]:
        return [(-x, -y, -z) for x, y, z in walk]
    return walk


FOLDS = (aligned, shared, drift, tilted_sheet)


def block(word):
    return upright(max((f(word) for f in FOLDS), key=lambda w: score(word, w)))


def join(word, indices, size, choose=block):
    """Use the first size-2 H residues of each full chunk for a local fold."""
    out = []
    for i in range(0, len(indices) - size + 1, size):
        start = indices[i]
        stop = indices[i + size - 3] + 1
        local = choose(word[start:stop])
        x, y, z = out[-1] if out else (0, 0, -1)
        distance = start - len(out) + 1
        out.extend((x, y, z + j) for j in range(1, distance))
        shift = diff((x, y, z + distance), local[0])
        out.extend(move(p, shift) for p in local)
    x, y, z = out[-1] if out else (0, 0, -1)
    out.extend((x, y, z + j + 1) for j in range(len(word) - len(out)))
    return out


def solve(s):
    best = previous(s)
    indices = [i for i, x in enumerate(s) if x == 'H']
    if len(indices) >= 8:
        best = max((best, tilted_sheet(s)), key=lambda w: score(s, w))
    size = 128
    while size <= len(indices):
        best = max((best, join(s, indices, size)), key=lambda w: score(s, w))
        size *= 2
    return best


if __name__ == '__main__':
    import sys

    s = sys.argv[1]
    path = solve(s)
    print(score(s, path), path)
