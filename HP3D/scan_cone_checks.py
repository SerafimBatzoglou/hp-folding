"""Dual halfspace enumeration, cyclic masks and physical potentials for SCAN_CONE."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm

from reservation_bound_checks import physical
from slot_cubic_checks import physical as windows
import scan_cone as alg

if not __debug__:
    raise RuntimeError('Enable assertions')


def pairing(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def normalize(r):
    den = lcm(*(a.denominator for a in r))
    ints = [int(z*den) for z in r]
    d = gcd(*ints)
    return tuple(k//d for k in ints)


def independent(rows):
    # A nonvanishing minor modulo 1009 suffices as a lower bound on rank.
    pivots = {}
    for i, r in enumerate(rows):
        a = list(r)
        for t, x in enumerate(a):
            x %= 1009
            if not x:
                continue
            if t not in pivots:
                pivots[t] = [(z*pow(x, -1, 1009)) % 1009 for z in a]
                yield i
                break
            for j, v in enumerate(pivots[t]):
                a[j] = (a[j]-x*v) % 1009


def dual(rows):
    # Compute the polar directly, beginning with nine independent periods.
    start = list(independent(rows))
    assert len(start) == 9
    chosen = [rows[j] for j in start]
    A = [list(map(Q, ray))+[Q(i == j) for i in range(9)] for j, ray in enumerate(chosen)]
    for i in range(9):
        k = next(j for j in range(i, 9) if A[j][i])
        A[i], A[k] = A[k], A[i]
        A[i] = [x/A[i][i] for x in A[i]]
        for j in range(9):
            if j != i:
                A[j] = [a-A[j][i]*b for a, b in zip(A[j], A[i], strict=True)]
    normals = {normalize(col) for col in zip(*(f[9:] for f in A), strict=True)}
    for row in rows:
        if row in chosen:
            continue
        active = {x: {r for r in chosen if not pairing(r, x)} for x in normals}
        cost = {x: pairing(row, x) for x in normals}
        updated = {x for x in normals if cost[x] >= 0}
        for x, y in product(normals, repeat=2):
            if not cost[x] < 0 < cost[y]:
                continue
            shared = active[x] & active[y]
            if any(shared <= active[z] for z in normals if z != x and z != y):
                continue
            updated.add(normalize([cost[y]*a-cost[x]*b for a, b in zip(x, y, strict=True)]))
        chosen.append(row)
        normals = updated
    assert len(normals) == 30 and normals == set(alg.forms())
    return normals


def observe(z):
    v, r = z[4], z[3]
    def scan(i):
        S = r+z[i+27]-z[2]-v
        return S, z[i+61], z[i+42]-z[i+52], r-S-z[i+31]
    return (v, *sum(zip(scan(0), scan(286), strict=True), ()),
            *(z[i]-z[286+i] for i in (29, 52, 71, 187, 199, 203)))


def lifted(normals, changes):
    for f in normals:
        C = {ij: pairing(f, y[:9]) for ij, y in changes.items()}
        # A separable cost on ordered pairs, computed from actual periods.
        for i, j in product(range(7), repeat=2):
            assert C[i, j] == C[i, 0]+C[0, j]-C[0, 0]
            if i == j:
                assert C[i, i] >= 0
        for choice in product((0, 1), repeat=7):
            def coefficient(k):
                return -C[k, 0] if choice[k] else C[0, k]-C[0, 0]
            yield f+tuple(coefficient(k)-coefficient(6) for k in range(6))


def verify_geometry():
    R = {word: observe(physical(word)) for _, word in alg.examples()}
    assert len(R) == 67 and all(y == R[w] for y, w in alg.examples())
    base = [x[:9] for x in R.values() if not any(x[9:])]
    assert len(base) == 25
    normals = dual(base)
    changes = {(i, j): observe(physical('1'+'2'*(1+j)+'0'+'2'*(1+i)))
               for i, j in product(range(7), repeat=2)}
    forms = set(lifted(normals, changes))
    assert len(forms) == 614 and forms == {r for f in normals for r in alg.lift(f)}
    item = R.pop('0222')
    assert tuple(2*k for k in item) == tuple(a+b for a, b in zip(changes[2, 3], changes[3, 2]))
    assert len(list(independent(R.values()))) == 15
    assert all(len(list(independent(f for f in forms if pairing(f, x) == 0))) == 14
               for x in R.values())
    facets = set()
    for f in forms:
        assert min(pairing(f, x) for x in R.values()) == 0
        if len(list(independent(x for x in R.values() if not pairing(f, x)))) == 14:
            facets.add(normalize(f))
    assert len(facets) == 610
    for f in forms-facets:
        assert f[:9]+(1, 0, 0, 0, 0, 0) in facets
        assert f[:9]+(-1, 0, 0, 0, 0, 0) in facets and not any(f[9:])
    print('25 neutral periods, 49 ordered pairs, 66 extreme rays, 610 facets', flush=True)
    return forms


def verify_arcs(forms):
    words, arcs, size = windows((27, 29, 31, 42, 52, 61, 71, 187, 199, 203))
    obs = list(map(observe, words))
    for f in forms:
        costs = [pairing(f, x) for x in obs]
        p = [0]*size
        for _ in range(size):
            before = p[:]
            for a, b, i in arcs:
                if p[a] > p[b]+costs[i]:
                    p[a] = p[b]+costs[i]
            if before == p:
                break
        assert all(p[a]-p[b] <= costs[i] for a, b, i in arcs)
    print(len(forms)*len(arcs), 'physical arc tests', flush=True)


if __name__ == '__main__':
    verify_arcs(verify_geometry())
