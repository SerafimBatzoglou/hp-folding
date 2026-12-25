"""Pair gaps on a thin sheet if they cannot all borrow neighboring slots."""

from collections import deque
from fractions import Fraction
from math import isqrt
from fold import bridge, gap, score, split
from pivot import counts, solve as previous
from special import site
from transverse import across, lanes


def masks(gs):
    """Unmatched long gaps and reserved indices of the horizontal matching."""
    n = len(gs)
    used = bytearray(t > 0 for t in gs)
    wait = bytearray(n)
    for i, t in enumerate(gs):
        if t < 2:
            continue
        if i and not used[i - 1]:
            used[i - 1] = 1
        elif i + 1 < n and not used[i + 1]:
            used[i + 1] = 1
        else:
            wait[i] = 1
    return wait, used


def estimates(gs):
    """Mean geometric lower bound including nine per blocked transverse request."""
    h = len(gs) + 1
    limit = isqrt(h)
    a, b = (int.from_bytes(mask, 'little') for mask in masks(gs))
    pairs = [0]
    for q in range(1, 2 * limit):
        pairs.append(pairs[-1] + (a & (b >> (16 * q))).bit_count() + (b & (a >> (16 * q))).bit_count())
    for w in range(2, limit + 1):
        f = pairs[2 * w - 1] - pairs[w] + pairs[w - 1]
        yield Fraction(2 * ((9 * w - 5) * h - 12 * w * w + 3 * w + 2) - 9 * f, 4 * w), w


def match(gs, w, t, target=across):
    """Maximum slot matching covering every demand with a free right neighbor."""
    active = {}
    for i, m in enumerate(gs):
        if m:
            a, k = divmod(t + i, w)
            if k < w - 1:
                active[a, k] = i
    graph = {}
    chosen = {}
    owner = {}
    for (a, k), i in active.items():
        if gs[i] < 2:
            continue
        right = (a, k + 1)
        graph[i] = [z for z in (right, (a, k - 1), target(a, k, w)) if z not in active]
        if right not in active:
            chosen[i] = right
            owner[right] = i
    return augment(graph, chosen, owner)


def augment(graph, chosen, owner):
    """Complete an existing matching, preserving coverage of matched demands."""
    # Hopcroft-Karp phases. Layer the alternating paths, marking a
    # free terminal by None. Keep a stack to avoid a recursion limit.
    while True:
        roots = [i for i in graph if i not in chosen]
        depth = dict.fromkeys(roots, 0)
        queue = deque(roots)
        while queue:
            i = queue.popleft()
            if None in depth and depth[i] >= depth[None]:
                break
            for slot in graph[i]:
                j = owner.get(slot)
                if j not in depth:
                    depth[j] = depth[i] + 1
                    if j is not None:
                        queue.append(j)
        if None not in depth:
            return chosen, roots
        for root in roots:
            stack = [root]
            while stack:
                i = stack[-1]
                for slot in graph[i]:
                    j = owner.get(slot)
                    if depth.get(j) != depth[i] + 1:
                        continue
                    if j is not None:
                        stack.append(j)
                    else:
                        while stack:
                            v = stack.pop()
                            del depth[v]
                            owner[slot] = v
                            chosen[v], slot = slot, chosen.get(v)
                    break
                else:
                    del depth[stack.pop()]


def bypass_gap(m, i, w):
    """Cross two internal steps with the H between the gaps carried on the ladder."""
    x, y, z = site(i, w)
    sign = 1 - 2 * ((i // w) % 2)
    u = 2 * y - 1
    a = (x + int(sign > 0) - y, y + u, z)
    b = (a[0] + sign, y + u, z)
    return gap(m, a, a, b, (0, u, 0))


def build(head, gs, tail, w, t, chosen, missed, route=lanes, pair=bypass_gap):
    x, y, z = site(t, w)
    out = [(x, y, z - j) for j in range(head, 0, -1)] + [(x, y, z)]
    missed = set(missed)
    i = 0
    while i < len(gs):
        a, k = divmod(t + i, w)
        if i in missed:
            assert k + 2 < w and gs[i + 1]
            out.extend(pair(gs[i] + 1 + gs[i + 1], t + i, w))
            i += 2
        else:
            if gs[i]:
                if k == w - 1:
                    out.extend(bridge(out[-1], site(t + i + 1, w), gs[i]))
                else:
                    out.extend(gap(gs[i], *route(a, k, w, chosen.get(i))))
            i += 1
        out.append(site(t + i, w))
    x, y, z = out[-1]
    return out + [(x, y, z + j + 1) for j in range(tail)]


def plan(gs):
    h = len(gs) + 1
    if h < 16:
        raise ValueError('Use earlier folds below 16 H')
    avg, w = max(estimates(gs))
    best = -10 * h
    for edges, t in counts(bytearray([1]) * h, w):
        if edges <= best:
            continue
        chosen, missed = match(gs, w, t)
        value = edges - 9 * len(missed)
        if value > best:
            best = value
            answer = (w, t, chosen, missed)
    assert best >= avg
    return best, answer


def bypass(s):
    head, gs, tail = split(s)
    _, choice = plan(gs)
    return build(head, gs, tail, *choice)


def solve(s):
    a = previous(s)
    if s.count('H') < 16:
        return a
    return max((a, bypass(s)), key=lambda w: score(s, w))


if __name__ == '__main__':
    import sys

    s = sys.argv[1]
    path = solve(s)
    print(score(s, path), path)
