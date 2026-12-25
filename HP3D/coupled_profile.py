"""Exact polytope of both ordered zero/long matchings. See COUPLED.md."""

from fractions import Fraction
from itertools import product
from math import gcd, lcm

if not __debug__:
    raise RuntimeError('Use assertions')


def vertices():
    # Symbol, partner displacement in the forward scan, then the reverse scan.
    return [(1, 0, 0)]+list(product((0, 2), (-1, 0, 1), (-1, 0, 1)))


def allowed(left, right):
    a, b = left[0], right[0]
    possible = {a, b} == {0, 2}
    for p, q in zip(left[1:], right[1:]):
        if (p == 1) != (q == -1) or p == 1 and not possible:
            return False
    if possible:
        # On each eligible edge, the earlier endpoint is matched.
        return left[1] != 0 and right[2] != 0
    return True


def edges():
    nodes = vertices()
    while True:
        pairs = [(i, j) for i in nodes for j in nodes if allowed(i, j)]
        new = sorted(set(i for i, _ in pairs) & set(j for _, j in pairs))
        if len(nodes) == len(new):
            return nodes, pairs
        nodes = new


def charge(a, b):
    """Vector (n,g,r,x,v,2p,delta,2lambda,2b,2u), using signed delta."""
    n = int(a[0] > 0)
    v = int(a[0] == 2 and a[1] != 0)
    row = [1, n, int(n and not b[0]), int(a[0] == 2)-v, v]
    scans = []
    for k, left, right in ((1, a, b), (2, b, a)):
        wait = left[0] == 2 and not left[k]
        start = not left[0] and not left[k]
        scans.append((int(wait and right[0] == 2 and not right[k]),
                      int(wait and right[0] == 2 and right[k] != 0),
                      int(start and bool(right[0] or right[k])),
                      int(start and right[0] == 1)))
    (p, z, r, t), (q, w, s, u) = scans
    return tuple(row+[p+q, p-q, z+w, r+s, t+u])


def inequalities():
    """Coefficient vectors of the nonnegative forms in COUPLED Section 2."""
    # One representative when the difference has both signs.
    rows = [
        (0, 0, -2, 0, 2, 0, 0, 0, 0, 1),
        (0, 0, -2, 2, 4, -1, 3, -2, -1, 2),
        (0, 0, 0, 0, 0, 0, 0, 0, 0, 1),
        (0, 0, 0, 0, 0, 0, 0, 0, 1, -1),
        (0, 0, 0, 0, 0, 0, 1, 1, 0, 0),
        (0, 0, 0, 0, 0, 1, 1, 0, 0, 0),
        (0, 0, 0, 0, 2, 0, 1, -1, -1, 1),
        (0, 0, 0, 2, 0, -1, 3, 0, 0, 0),
        (0, 0, 0, 2, 0, -1, 0, -1, 0, 0),
        (0, 0, 0, 2, 2, -1, 3, -2, 0, 0),
        (0, 0, 2, 0, -1, 0, 1, 0, 0, -1),
        (0, 0, 2, 0, 0, 0, 1, -1, 0, -1),
        (0, 0, 2, 0, 0, 0, 2, 0, -1, 0),
        (0, 1, -1, -1, 0, 0, 1, 0, 0, 0),
        (0, 2, 0, -4, -2, 1, 0, 1, 0, -1),
        (2, -2, 0, 0, -2, 0, 0, 0, -1, 0),
    ]
    return rows+[row[:6]+(-row[6],)+row[7:] for row in rows if row[6]]


def dot(v, w):
    return sum(a*b for a, b in zip(v, w, strict=True))


def primitive(v):
    factor = lcm(*(x.denominator for x in v))
    w = [int(x*factor) for x in v]
    d = gcd(*w)
    return tuple(x//d for x in w)


def reduce_rows(rows):
    """Gauss-Jordan elimination. Keep the original indices of pivot rows."""
    m = [list(map(Fraction, row)) for row in rows]
    order = list(range(len(rows)))
    r = 0
    for k in range(10):
        i = next((j for j in range(r, len(m)) if m[j][k]), None)
        if i is None:
            continue
        m[i], m[r] = m[r], m[i]
        order[i], order[r] = order[r], order[i]
        m[r] = [t/m[r][k] for t in m[r]]
        for j in range(len(m)):
            if j != r and m[j][k]:
                m[j] = [b-m[j][k]*a for a, b in zip(m[r], m[j])]
        r += 1
    return order[:r], m[:r]


def halfspaces(rows):
    """Intersect the half-spaces exactly, starting with an invertible basis."""
    n = len(rows)
    idx, inv = reduce_rows([row+tuple(i == j for j in range(n)) for i, row in enumerate(rows)])
    assert len(idx) == 10
    active = [rows[i] for i in idx]
    rays = {primitive([r[10+j] for r in inv]) for j in idx}
    assert all(dot(c, v) >= 0 for v in rays for c in active)
    for cut in rows:
        if cut in active:
            continue
        signs = {v: dot(cut, v) for v in rays}
        keep = {v for v in rays if signs[v] >= 0}
        incident = {v: {i for i, c in enumerate(active) if not dot(v, c)} for v in rays}
        for a, b in product(list(keep), rays-keep):
            shared = incident[a] & incident[b]
            if not signs[a] or len(shared) < 8:
                continue
            if len(reduce_rows([active[i] for i in shared])[0]) == 8:
                keep.add(primitive([signs[a]*y-signs[b]*x for x, y in zip(a, b)]))
        active.append(cut)
        rays = keep
    return rays


def audit():
    nodes, pairs = edges()
    root = (1, 0, 0)
    for reverse in (False, True):
        reach = {root}
        arcs = [(b, a) if reverse else (a, b) for a, b in pairs]
        for _ in nodes:
            reach.update([b for a, b in arcs if a in reach])
        assert reach == set(nodes)

    # Construct potentials from shortest paths and then verify every inequality.
    forms = inequalities()
    for row in forms:
        dist = {v: 0 for v in nodes}
        weights = [(a, b, dot(row, charge(a, b))) for a, b in pairs]
        for _ in nodes[1:]:
            for a, b, w in weights:
                dist[b] = min(dist[b], dist[a]+w)
        assert all(dist[b] <= dist[a]+w for a, b, w in weights)
    extreme = halfspaces(forms)
    assert all(v[0] > 0 for v in extreme)
    assert all(len(reduce_rows([v for v in extreme if not dot(v, row)])[0]) == 9
               for row in forms)
    print('States, arcs, facets, vertices', len(nodes), len(pairs), len(forms), len(extreme),
          flush=True)
    return extreme


if __name__ == '__main__':
    audit()
