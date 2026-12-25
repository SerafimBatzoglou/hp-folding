"""Put a positive gap across the outer sites of two filled columns."""
from fractions import Fraction as F
from itertools import groupby

import aligned
import crossing
from fold import score, split
import ladder_returns
from ladder_returns import RATIO, counts, passes, project, upper
from ridge_slots import allowance
import shells
from thick import level, side_gap


def runs(word):
    """Projected H runs with the length of the following internal P string."""
    reduced = project(word)
    head = len(reduced)-len(reduced.lstrip('P'))
    if head == len(word):
        return head, [], 0
    lengths = [sum(1 for _ in block) for _, block in groupby(reduced.strip('P'))]
    lengths.append(0)
    return head, list(zip(lengths[::2], lengths[1::2])), len(reduced)-len(reduced.rstrip('P'))


def plan(word):
    head, parts, tail = runs(word)
    columns = []
    changes = {}
    i = 0
    while i < len(parts):
        n, m = parts[i]
        if n == 2:
            columns.extend([(1, 0, 0), (1, m, 0)])
            i += 1
            continue
        j = i+1
        while j < len(parts) and parts[j][0] >= 4:
            j += 1
        single = sum(k for k, _ in parts[i:j]) % 2
        if single:
            columns.append((1, 0, 0))
        used = single
        for k, gap in parts[i:j]:
            left = k-used
            columns.extend([(2, 0, 0)]*(left//2))
            if left % 2:
                assert gap and left >= 1
                changes[len(columns)] = gap
                columns.extend([(2, 0, 0), (2, 0, 0)])
                used = 3
            else:
                assert left >= 2
                columns[-1] = (2, gap, 0)
                used = 0
        assert used == 0
        i = j
    return head, columns, tail, changes


def build(info, w, t):
    head, original, tail, changes = info
    columns = original.copy()
    live = {}
    for i, m in changes.items():
        k = (i+t) % w
        if k == 0:
            # Move the first bead into the preceding seam.
            assert i and columns[i-1][1] == 0
            columns[i-1] = (columns[i-1][0], m+1, 0)
            columns[i] = (1, 0, 0)
        elif k == w-1:
            # Keep the first and last beads, with the two middle ones in the seam.
            columns[i] = (1, m+2, 0)
            columns[i+1] = (1, 0, 0)
        else:
            live[i] = m
    bare = aligned.build(head, columns, tail, w, t)
    path = []
    start = 0
    at = head
    for i, (size, m, _) in enumerate(columns):
        if i in live:
            q = i+t
            a, b, c, d = (level(w, q+x, y) for x, y in ((0, 1), (1, 1), (0, 0), (1, 0)))
            assert bare[at:at+4] == [a, c, b, d]
            path.extend(bare[start:at])
            path.append(a)
            path.extend(side_gap(live[i], q, 1, 1, w))
            path.extend((b, c, d))
            start = at+4
        at += size+m
    path.extend(bare[start:])
    return path


def masks(info):
    holes = bytes(a == 1 for a, _, _ in info[1])
    return holes, bytes(len(holes))


def lower(info):
    holes, _ = masks(info)
    N = len(holes)
    if not N:
        return F(0)
    B = sum(holes)
    n = 2*N-B
    a = len(info[3])+sum(m > 0 for _, m, _ in info[1])
    return F(17*n-15*B, 4)+a+ladder_returns.pairs(holes)+F(2*B*B, N)


def direct(word):
    info = plan(word)
    return build(info, *ladder_returns.placement(*masks(info)))


def linear(h, g, r, ell, y, u):
    """Estimate allowing two-H and three-H runs, up to bounded end terms."""
    return F(17*(h-g)+21*r-41*y-15*u, 4)


def new_class(word):
    h, g, r, ell, y = counts(word)
    if not h:
        return False
    bound = 20*h-2*g-3*(r+ell)-allowance(g, r, ell)
    strip = F(734*h-113*g-122*r, 200)
    flags = ''.join('1' if m else '0' for m in split(word)[1])
    u = sum(flags.startswith('1001', i) for i in range(len(flags)))
    best = max(strip, linear(h, g, r, ell, y, u),
               lower(plan(word)), lower(plan(word[::-1])))
    return 10**6*(16*best-3*bound) >= 16*h


def covered(word):
    return new_class(word) or ladder_returns.covered(word)


def fast(word):
    path = ladder_returns.fast(word)
    if not new_class(word) or passes(word, score(word, path), (3, 4)):
        return path
    if project(word).count('H') >= 64:
        path = max((path, direct(word), direct(word[::-1])[::-1]), key=lambda w: score(word, w))
    if word.count('H') >= 473 and not passes(word, score(word, path), (3, 4)):
        path = max((path, crossing.guarded_strip(word)), key=lambda w: score(word, w))
    return path


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
