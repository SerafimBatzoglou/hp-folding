"""Exact cone of all changes between the two greedy scans, through length six."""
from itertools import product
from math import gcd

import fourth_run_profile
from scan_budget import deviations
from slot_cubic import potentials
import window_sheet
from window_sheet_checks import annotate

if not __debug__:
    raise RuntimeError('Enable assertions')

# Eight entries after v = 1. Each period is cut anywhere except when
# converting it into a walk on the paired automaton.
SINGLE = {
    '11000000': '012', '00000011': '002', '11111100': '022', '11110000': '0222',
    '00000001': '0012', '00000010': '0021', '11101000': '0122', '11010100': '0221',
    '10000001': '00102', '00101001': '00122', '01000010': '00201', '00010110': '00221',
    '11100000': '01222', '11010000': '02221', '00100001': '001222', '00010010': '002221',
}
DOUBLE = ('0022', '002212', '0022212', '002122', '00222', '00222122',
          '0021222', '00221222', '002222')


def base():
    for raw, word in SINGLE.items():
        yield (1, *map(int, raw)), word
    for (a, b), word in zip(product(range(3), repeat=2), DOUBLE, strict=True):
        yield (2, 1, 1, int(a > 0), int(b > 0), int(a == 1), int(b == 1), 0, 0), word


def change(i, j):
    return (1, 1, 1, int(j > 1), int(i > 1), int(j == 2), int(i == 2), 0, 0,
            *(int(t == i)-int(t == j) for t in range(1, 7)))


def examples():
    for x, word in base():
        yield x+(0,)*6, word
    for i, j in product(range(1, 8), repeat=2):
        if i != j:
            yield change(i, j), '1'+'2'*j+'0'+'2'*i


def slacks(y):
    v, S, T, u, w, b, d, a, c = y
    for s, t, U, W, B, D, A, C in ((S, T, u, w, b, d, a, c), (T, S, w, u, d, b, c, a)):
        yield from (2*s+A+C-v, A, B, U-B, s-t+A, s-U+C, s,
                    2*s-t-W+A, v-t-C, v-W-C, v+s-t-U+B-D,
                    v+s-t-W-B+D, v+s-t-W-C, 2*v-t-U+B-D-A-C, 2*v-t-W-B+D-A-C)


def unit(n, k):
    return tuple(int(k == i) for i in range(n))


def forms():
    return tuple(zip(*(slacks(unit(9, i)) for i in range(9)), strict=True))


def lift(f):
    v, S, T, u, w, b, d, a, c = f
    # Share the cost of the first three coordinates between the
    # positive and negative endpoints by assigning it to the positive.
    left = [v+S+T+t for t in (0, w+d, w, w, w, w, w)]
    right = [0, u+b, u, u, u, u, u]
    assert all(x+y >= 0 for x, y in zip(left, right, strict=True))
    for slopes in product(*[(x, -y) for x, y in zip(left, right, strict=True)]):
        yield f+tuple(slopes[6]-k for k in slopes[:6])


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def primitive(a):
    d = gcd(*a)
    assert d
    return tuple(x//d for x in a)


def rank(rows):
    pivots = {}
    for r in rows:
        while any(r):
            i = next(j for j, v in enumerate(r) if v)
            if i not in pivots:
                pivots[i] = primitive(r)
                break
            b = pivots[i]
            r = tuple(b[i]*s-r[i]*t for s, t in zip(r, b, strict=True))
    return len(pivots)


def base_cone():
    # Start from the nonnegative orthant. Only pairs spanning an edge
    # of a transverse slice can create a new extreme ray at a cut.
    constraints = [unit(9, j) for j in range(9)]
    rays = set(constraints)
    for f in forms():
        vals = {r: dot(f, r) for r in rays}
        active = {r: {c for c in constraints if dot(c, r) == 0} for r in rays}
        updated = {r for r in rays if vals[r] >= 0}
        for p in rays:
            if vals[p] <= 0:
                continue
            for q in rays-updated:
                if rank(active[p] & active[q]) == 7:
                    updated.add(primitive(tuple(vals[p]*y-vals[q]*x for x, y in zip(p, q, strict=True))))
        constraints.append(f)
        rays = updated
    assert rays == {r for r, _ in base()} and len(rays) == 25
    # The initial coordinate restrictions follow from the panel of 30 forms.
    for i in range(9):
        assert unit(9, i) in forms() or any(
            tuple(x+y for x, y in zip(f, g, strict=True)) == unit(9, i)
            for f, g in product(forms(), repeat=2)) or i == 0
    # v >= T+c and T,c >= 0.
    assert (1, 0, -1, 0, 0, 0, 0, 0, -1) in forms()


def incidence(rows):
    rays = [x for x, _ in examples()]
    assert len(set(rays)) == len(rays) == 67 and rank(rays) == 15
    assert min(dot(r, y) for r in rays for y in rows) == 0
    discard = (1, 1, 1, 1, 1, 0, 0, 0, 0)+(0,)*6
    assert tuple(2*t for t in discard) == tuple(
        a+b for a, b in zip(change(3, 4), change(4, 3), strict=True))
    extreme = [r for r in rays if r != discard]
    assert all(rank(f for f in rows if not dot(f, r)) == 14 for r in extreme)
    facets = [f for f in rows if rank(r for r in extreme if not dot(f, r)) == 14]
    assert len(set(map(primitive, facets))) == 610
    print(len(extreme), 'extreme rays and', len(facets), 'facets', flush=True)


def verify():
    base_cone()
    rows = set(r for f in forms() for r in lift(f))
    assert len(rows) == 614
    incidence(rows)
    big, colors, small, edges = fourth_run_profile.graph(True)
    lookup = {(a, b): z for a, b, z in big}
    final, rename = window_sheet.remember(small)
    assert final == edges
    edge_set = set(edges)
    costs = {z: tuple(sum(w*z[j] for j, w in f.items()) for f in deviations())
             for _, _, z in edge_set}
    for ray, word in examples():
        w = list(map(int, word))
        start = next(i for i in range(len(w)) if {w[i-1], w[i]} != {0, 2})
        path = annotate(w[start:]+w[:start])
        trail = (path*6)[-6:]+path
        chain = [(trail[j-6:j], trail[j-5:j+1]) for j in range(6, len(trail))]
        bit = next(1-lookup[a, b][7] for a, b in reversed(chain) if lookup[a, b][3])
        initial = bit
        cols = []
        for a, b in chain:
            z = bytearray(lookup[a, b])
            z[8] = bit*z[7]
            fresh = 1-z[7] if z[3] else bit
            assert (rename[2*colors[a]+bit], rename[2*colors[b]+fresh], bytes(z)) in edge_set
            cols.append(costs[bytes(z)])
            bit = fresh
        assert bit == initial and tuple(map(sum, zip(*cols, strict=True))) == ray, word
    for row in rows:
        weights = {z: dot(row, val) for z, val in costs.items()}
        assert potentials([(a, b, weights[z]) for a, b, z in edges]), row
    print(len(rows)*len(edges), 'arc tests and 67 cycle witnesses')


if __name__ == '__main__':
    verify()
