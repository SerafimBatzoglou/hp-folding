"""Keep displaced H's near the thin sheet when a neighboring gap is single."""

from fractions import Fraction
from math import isqrt

import drift
from bypass import masks, match
from fold import bridge, gap, score, split
from pivot import counts
from rebate import block as old_block
from scales import diagonal, oblique, join
from slant import solve as previous
from special import site
from transverse import across, lanes


def prepare(gs):
    """Original horizontal assignments, waiting requests, reserved slots and starts."""
    need, used = masks(gs)
    # Reserve a guard for the extra slot just beyond the last station.
    used.append(1)
    starts = bytearray(x and (i == 0 or not used[i-1]) for i, x in enumerate(used))
    shifts = [0]*len(gs)
    taken = bytearray(g > 0 for g in gs)
    for i, m in enumerate(gs):
        if m < 2 or need[i]:
            continue
        step = -1 if i and not taken[i-1] else 1
        assert i+step < len(gs) and not taken[i+step]
        taken[i+step] = 1
        shifts[i] = step
    assert taken == used[:-1]
    return need, used, starts, shifts


def means(data):
    """Guaranteed mean of the remaining geometric count at each width."""
    need, used, starts, shifts = data
    h = len(used)
    a, b, c = (int.from_bytes(m, 'little') for m in (need, used, starts))
    extra = 2*sum(bool(s) for s in shifts)
    loss = 0
    for j in range(1, h):
        i = 8*j
        m = a >> i
        loss += 7*((m & b).bit_count() + (a & (b >> i)).bit_count())
        loss += 2*((m & c).bit_count() + (a & (c >> i)).bit_count())
        if j >= 7 and j % 4 == 3:
            w = (j+1)//4
            full = 4*((9*w-5)*h - 12*w*w + 3*w + 2)
            yield Fraction(full-loss, 8*w) - extra, w


def trial(data, w, t, target):
    need, used, starts, shifts = data
    chosen, missed = {}, []
    for i, (wait, shift) in enumerate(zip(need, shifts)):
        if not wait and not shift:
            continue
        a, k = divmod(t+i, w)
        if k == w-1:
            continue
        if shift:
            chosen[i] = (a, k+shift)
        elif i+1 == len(need) or k+2 == w:
            chosen[i] = (a, k+1)
        else:
            q, r = target(a, k, w)
            j = q*w + r - t
            if 0 <= j < len(used) and used[j]:
                missed.append(i)
            else:
                chosen[i] = (q, r)
    return chosen, missed


def cover(gs, w, t, missed):
    """Minimum loss for disjoint adjacent pairs covering the missed indices."""
    if not missed:
        return 0, []
    n = len(gs)
    fail = set(missed)
    inf = 10*n
    dp = [0]*(n+2)
    take = bytearray(n)
    for i in reversed(range(n)):
        dp[i] = inf if i in fail else dp[i+1]
        if (i+1 < n and (i+t) % w < w-2 and gs[i] and gs[i+1]
                and (i in fail or i+1 in fail)):
            pay = 7 if 1 in (gs[i], gs[i+1]) else 9
            if pay + dp[i+2] < dp[i]:
                dp[i] = pay + dp[i+2]
                take[i] = 1
    assert dp[0] < inf
    pairs = []
    i = 0
    while i < n:
        if take[i]:
            pairs.append(i)
        i += 1 + take[i]
    return dp[0], pairs


def detour(m, n, i, w, route):
    a, k = divmod(i, w)
    assert k < w-2 and min(m, n) > 0 and max(m, n) >= 2
    left, _, _, v = route(a, k, w, None)
    right = route(a, k+1, w, None)[0]
    middle = site(i+1, w)
    if n == 1:
        return gap(m+1, left, left, right, v) + [middle]
    if m == 1:
        return [middle] + gap(n+1, left, left, right, v)
    return gap(m+1+n, left, left, right, v)


def build(head, gs, tail, w, t, tilted, chosen, pairs):
    route = diagonal if tilted else lanes
    x, y, z = site(t, w)
    out = [(x, y, z-j) for j in range(head, -1, -1)]
    use = set(pairs)
    i = 0
    while i < len(gs):
        if i in use:
            out.extend(detour(gs[i], gs[i+1], t+i, w, route))
            i += 2
        else:
            a, k = divmod(t+i, w)
            if gs[i]:
                if k == w-1:
                    out.extend(bridge(out[-1], site(t+i+1, w), gs[i]))
                else:
                    out.extend(gap(gs[i], *route(a, k, w, chosen.get(i))))
            i += 1
        out.append(site(t+i, w))
    x, y, z = out[-1]
    return out + [(x, y, z+j+1) for j in range(tail)]


def plan(gs):
    h = len(gs)+1
    if h < 8:
        raise ValueError('Use earlier candidates below eight H residues')
    data = prepare(gs)
    bound, w = max(means(data))
    best = -10*h
    for value, t in counts(bytearray([1])*h, w):
        if value <= best:
            continue
        for tilted, target in enumerate((across, oblique)):
            for maximize in ((False, True) if w <= isqrt(h) else (False,)):
                slots, missed = match(gs, w, t, target) if maximize else trial(data, w, t, target)
                cost, pairs = cover(gs, w, t, missed)
                if value-cost > best:
                    best = value-cost
                    choice = w, t, tilted, slots, pairs
                if not cost:
                    break
            if best == value:
                break
    assert best >= bound
    return best, choice


def elbow(word):
    head, gs, tail = split(word)
    _, choice = plan(gs)
    return build(head, gs, tail, *choice)


BARS = (
    ((0, 3), (0, 3)), ((0, 3), (-1, 3)), ((0, 4), (0, 3)), ((0, 4), (0, 4)),
    ((0, 4), (-1, 4)), ((0, 5), (1, 4)), ((0, 5), (0, 4)), ((0, 5), (0, 5)),
)


def longer(word):
    head, gs, tail = split(word)
    if head == len(word):
        return [(i, 0, 0) for i in range(head)]
    shapes = [drift.bar(j, BARS) for j in range(len(BARS))]
    _, planes = drift.plan(gs, shapes, len(BARS))
    return drift.build(head, gs, tail, planes, BARS)


def block(word):
    return max((old_block(word), elbow(word), longer(word)), key=lambda path: score(word, path))


def solve(word):
    best = max((previous(word), longer(word)), key=lambda path: score(word, path))
    indices = [i for i, x in enumerate(word) if x == 'H']
    if len(indices) >= 8:
        best = max((best, elbow(word)), key=lambda path: score(word, path))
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
