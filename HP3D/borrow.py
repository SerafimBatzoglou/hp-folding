"""Movable two-row layers with internal slots borrowed from HH steps."""

import drift
from elbow import BARS, prepare
from flank import solve as previous
from fold import score, split
from scales import join
from taper import block as old_block


def route(a, b, m, left, right, shift):
    """In-row long gaps borrow in geometric order at ends, chain order inside."""
    x, y, z = a
    if m < 2 or y != b[1] or z != b[2]:
        return drift.route(a, b, m)
    if min(x, b[0]) == left:
        take_left = True
    elif max(x, b[0]) == right:
        take_left = False
    else:
        if not shift:
            raise ValueError('Unassigned long gap inside row')
        take_left = shift*(b[0]-x) < 0
    return drift.route(a, b, m, first=take_left)


def build(lead, gs, tail, planes, shifts):
    walk = [(0, 0, t) for t in range(-lead, 0)]
    i = 0
    for j, path in planes:
        if i:
            walk.extend(drift.route(walk[-1], path[0], gs[i-1]))
        walk.append(path[0])
        start = path[0][0]-BARS[j][path[0][1]][0]
        for a, b in zip(path, path[1:]):
            lo, hi = BARS[j][a[1]]
            walk.extend(route(a, b, gs[i], start+lo, start+hi-1, shifts[i]))
            walk.append(b)
            i += 1
        i += 1
    x, y, z = walk[-1]
    return walk+[(x, y, z+t+1) for t in range(tail)]


def plan(gs):
    # Only unmatched long gaps impose a forbidden position.
    need, _, _, shifts = prepare(gs)
    flags = [2*x for x in need]
    shapes = [drift.bar(i, BARS) for i in range(len(BARS))]
    value, planes = drift.plan(flags, shapes, len(BARS))
    return value, planes, shifts


def borrow(word):
    lead, gs, tail = split(word)
    if lead == len(word):
        return [(i, 0, 0) for i in range(lead)]
    _, planes, shifts = plan(gs)
    return build(lead, gs, tail, planes, shifts)


def block(word):
    return max((old_block(word), borrow(word)), key=lambda path: score(word, path))


def solve(word):
    best = max((previous(word), borrow(word)), key=lambda path: score(word, path))
    indices = [i for i, x in enumerate(word) if x == 'H']
    size = 128
    while size <= len(indices):
        other = join(word, indices, size, block)
        best = max((best, other), key=lambda path: score(word, path))
        size *= 2
    return best


if __name__ == '__main__':
    import sys
    word = sys.argv[1]
    walk = solve(word)
    print(score(word, walk), walk)
