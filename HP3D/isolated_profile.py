"""The joint matching and 11011 profile. See ISOLATED_PROFILE.md."""

from fractions import Fraction
from math import gcd
from pathlib import Path

import coupled_profile as old
import triple_profile

ROOT = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError('Enable assertions')


def periods():
    return {s: tuple(map(int, v)) for s, *v in
            map(str.split, (ROOT/'isolated_periods.txt').read_text().splitlines())}


def facets():
    return [tuple(map(int, row.split())) for row in
            (ROOT/'isolated_facets.txt').read_text().splitlines()]


def minimum(coefficients):
    """Minimum of a linear combination of rates, and a realizing period."""
    if len(coefficients) != 11:
        raise ValueError('Expected h,g,r,x,v,2p,delta,2lambda,t,w,z')
    return min((Fraction(old.dot(coefficients, v), v[0]), s) for s, v in periods().items())


def counts(gaps, *, close=False):
    a = tuple(gaps)
    bits = ''.join('1' if x else '0' for x in a)
    if close:
        bits = (bits+'1')*5
    z = sum(bits.startswith('11011', i) for i in range(len(a)+int(close)))
    return triple_profile.counts(a, close=close)+(z,)


def graph():
    """Remember 110 or 1101 while the current trailing run has length 0 or 1."""
    arcs = []
    for (a, k), (b, j), charge in triple_profile.graph()[1]:
        for pending in (range(2) if k < 2 else (0,)):
            next_pending = int(k >= 2) if j == 0 else (pending if j == 1 else 0)
            event = int(pending and k == 1 and j == 2)
            arcs.append(((a, k, pending), (b, j, next_pending), charge+(event,)))
    while True:
        keep = {i for i, _, _ in arcs} & {j for _, j, _ in arcs}
        rest = [(i, j, v) for i, j, v in arcs if i in keep and j in keep]
        if len(rest) == len(arcs):
            return keep, arcs
        arcs = rest


def rank(rows):
    """Integer elimination, used only to certify the dimensions of faces."""
    pivots = {}
    for row in rows:
        for j in range(11):
            x = row[j]
            if not x:
                continue
            if j not in pivots:
                pivots[j] = row
                break
            a = pivots[j]
            work = [a[j]*v-x*w for v, w in zip(row, a, strict=True)]
            g = gcd(*work)
            if not g:
                break
            row = tuple(v//g for v in work)
    return len(pivots)


def intersection(forms):
    """Intersect a product of the triple cone and a ray with the remaining cuts."""
    rays = {v+(0,) for v in triple_profile.periods().values()}
    rays.add((0,)*10+(1,))
    cuts = [f for f in forms if not f[-1]]
    cuts.append((0,)*10+(1,))
    assert cuts[-1] in forms
    for row in forms:
        if row in cuts:
            continue
        sign = {v: old.dot(v, row) for v in rays}
        keep = {v for v in rays if sign[v] >= 0}
        on = {v: {j for j, f in enumerate(cuts) if not old.dot(v, f)} for v in rays}
        for a in (v for v in rays if sign[v] > 0):
            for b in (v for v in rays if sign[v] < 0):
                shared = on[a] & on[b]
                if len(shared) >= 9 and rank(cuts[j] for j in shared) == 9:
                    w = tuple(sign[a]*y-sign[b]*x for x, y in zip(a, b, strict=True))
                    keep.add(tuple(q//gcd(*w) for q in w))
        rays = keep
        cuts.append(row)
    return rays


def verify():
    table, forms = periods(), facets()
    assert len(table) == len(set(table.values())) == 109
    assert len(forms) == len(set(forms)) == 104
    assert [row[:-1] for row in forms if row[-1] == 0] == triple_profile.facets()
    nodes, arcs = graph()
    assert (len(nodes), len(arcs)) == (36, 110)
    for row in forms:
        costs = [(a, b, old.dot(row, v)) for a, b, v in arcs]
        d = dict.fromkeys(nodes, 0)
        for _ in range(len(nodes)-1):
            for a, b, w in costs:
                d[b] = min(d[b], d[a]+w)
        assert all(d[b] <= d[a]+w for a, b, w in costs)
        assert minimum(row)[0] == 0
        assert rank(v for v in table.values() if not old.dot(row, v)) == 10
    assert rank(table.values()) == 11
    assert intersection(forms) == set(table.values())
    for w, v in table.items():
        assert len(w) == v[0]
        assert rank(row for row in forms if not old.dot(row, v)) == 10
    print('Graph', len(nodes), len(arcs), 'facets', len(forms), 'vertices', len(table))


if __name__ == '__main__':
    verify()
