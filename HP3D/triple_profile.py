"""Exact joint matching rates with overlapping triples and quadruples. See TRIPLE_PROFILE.md."""

from fractions import Fraction
from pathlib import Path

import coupled_profile as old
from contract import scan

ROOT = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Enable assertions")


def facets():
    with (ROOT/'triple_facets.txt').open() as source:
        return [tuple(map(int, line.split())) for line in source]


def periods():
    with (ROOT/'triple_periods.txt').open() as source:
        return {s: tuple(map(int, row)) for s, *row in map(str.split, source)}


def minimum(coefficients, *, short=False):
    """Exact minimum per H of a linear form on the limiting profiles, with witness."""
    if len(coefficients) != 10:
        raise ValueError('Expected coefficients on h,g,r,x,v,2p,delta,2lambda,t,w')
    return min((Fraction(old.dot(coefficients, v), v[0]), s)
               for s, v in periods().items() if not short or v[-1] == 0)


def counts(gaps, *, close=False):
    """Gap list to the ten integer coordinates. With close, pad by a cyclic single."""
    a = tuple(min(2, x) for x in gaps)
    h = len(a)+1
    miss = [scan(a, direction) for direction in (False, True)]
    pairs, into = [], []
    for step, absent in zip((1, -1), miss):
        pairs.append(sum(i+step in absent for i in absent))
        into.append(sum(0 <= i+step < len(a) and a[i+step] == 2 and i+step not in absent
                        for i in absent))
    x = len(miss[0])
    assert x == len(miss[1])
    flags = tuple(int(x > 0) for x in a)+(int(close),)
    g = sum(flags)
    hist = flags*4 if close else flags+(0, 0, 0)
    r = sum(hist[i] > hist[i+1] for i in range(h))
    t, w = (sum(all(hist[i:i+k]) for i in range(h)) for k in (3, 4))
    return h, g, r, x, a.count(2)-x, sum(pairs), pairs[0]-pairs[1], sum(into), t, w


def graph():
    """Attach the trailing positive count capped at four to the two scan arrows."""
    arcs = []
    for a, b in old.edges()[1]:
        for k in (range(1, 5) if a[0] else (0,)):
            j = min(4, k+1) if b[0] else 0
            w = old.charge(a, b)[:8]+(int(k >= 3), int(k == 4))
            arcs.append(((a, k), (b, j), w))
    states = {a for a, _, _ in arcs} | {b for _, b, _ in arcs}
    return states, arcs


def verify():
    forms = facets()
    assert len(forms) == len(set(forms)) == 70
    nodes, arcs = graph()
    for row in forms:
        cost = [(a, b, old.dot(row, w)) for a, b, w in arcs]
        value = dict.fromkeys(nodes, 0)
        for _ in range(len(nodes)-1):
            for a, b, k in cost:
                value[b] = min(value[b], value[a]+k)
        assert all(value[b] <= value[a]+k for a, b, k in cost)

    rays = old.halfspaces(forms)
    table = periods()
    assert set(table.values()) == rays and len(table) == len(rays) == 46
    assert all(len(s) == v[0] for s, v in table.items())
    assert all(old.dot(f, v) >= 0 for f in forms for v in rays)

    def rank(rows):
        return len(old.reduce_rows(list(rows))[0])

    assert rank(rays) == 10
    assert all(rank(v for v in rays if not old.dot(f, v)) == 9 for f in forms)
    assert all(rank(f for f in forms if not old.dot(f, v)) == 9 for v in rays)
    print(len(nodes), 'states', len(arcs), 'arcs', len(forms), 'facets', len(rays), 'vertices')
    print('W = 0', sum(not v[-1] for v in rays), 'vertices')


if __name__ == '__main__':
    verify()
