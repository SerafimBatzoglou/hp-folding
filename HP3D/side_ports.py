"""Bound strip depth instead of horizontal drift. See SIDE_PORTS.md."""

from fold import gap, ladder, move, score, split
import row_offsets as rows

GUARD = 48
EAST = (1, 0, 0)


def depth(p, dy):
    return -p[1] if dy < 0 else p[1]-1


def vertical(a, b, u):
    """Standardize the escaping legs at depth 12."""
    def prefix(p):
        n = 12-depth(p, u[1])
        return [move(p, u, i) for i in range(n)], move(p, u, n)
    left, v = prefix(a)
    right, w = prefix(b)
    return left, right, v, w, (0, u[1], 0)


def east(a, b, u):
    """The west column continues one more step in depth, then steps east."""
    x = min(a[0], b[0])
    j = 30-x

    def prefix(p):
        if a[2] != b[2]:
            # A rung joining consecutive levels has equal tip abscissae.
            if a[0] != b[0]:
                raise ValueError('The two cross-level rays must align')
            return [move(p, u, i) for i in range(j-12)], move(p, u, j-12)
        west = p[0] == x
        n = j-int(not west)-12
        v = move(p, u, n)
        pts = [move(p, u, i) for i in range(n)]
        if west:
            pts.append(v)
            v = move(v, EAST)
        return pts, v

    left, v = prefix(a)
    right, w = prefix(b)
    return left, right, v, w, EAST


def detour(n, spec):
    """Receive coordinates before applying the horizontal displacement."""
    if n < 2 or not spec[3][1]:
        return gap(n, *spec)
    _, a, b, u = spec
    lo, hi = [], []
    for turn in (vertical, east):
        left, right, v, w, axis = turn(a, b, u)
        k = len(left)+len(right)
        if n < k+2:
            break
        n -= k
        lo.extend(left)
        hi.extend(right)
        a, b, u = v, w, axis
    return lo+ladder(n, a, b, u)+hi[::-1]


def build(gaps, labels, offsets):
    return rows.build(gaps, labels, offsets, detour=detour)


def arms(path, prefix, suffix):
    """Join the ends to the two depth extrema, then interchange y and z."""
    def arm(p, length, sign):
        x, y, z = p
        if z or length < GUARD:
            raise ValueError('Need a complete strip and two guards')
        return [(x, y+sign*i, -1) for i in range(length)]
    walk = arm(path[0], prefix, -1)[::-1]+path+arm(path[-1], suffix, 1)
    return [(x, z, y) for x, y, z in walk]


def fixed(gaps, labels, band=1):
    bridges = []
    t = 0
    for j in labels:
        if t:
            bridges.append(gaps[t-1])
        t += rows.size(j)
    if t != len(gaps)+1:
        raise ValueError('Wrong number of H sites for this partition')
    return rows.optimize([[j] for j in labels], bridges, band)


def guarded(word, planner):
    """Use any exact middle plan given as (geometric edges, labels, offsets)."""
    h = [i for i, c in enumerate(word) if c == 'H']
    if len(h) < 2*GUARD+9:
        raise ValueError('Need at least 105 H sites')
    i, j = h[GUARD], h[-GUARD-1]
    gaps = split(word[i:j+1])[1]
    _, labels, offsets = planner(gaps)
    return arms(build(gaps, labels, offsets), i, len(word)-1-j)


def combined(word, w, t, planner):
    """Adjoin this candidate to the core competition at any admissible scale."""
    import cluster_gain
    return max((cluster_gain.block(word, w, t), guarded(word, planner)),
               key=lambda path: score(word, path))
