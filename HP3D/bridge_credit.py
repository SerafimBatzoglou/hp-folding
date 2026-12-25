"""Pay for the H skipped on an interlevel bridge. See BRIDGE_CREDIT.md."""
from functools import cache, partial
from itertools import product

import crossing
import endpoint_bonus
from fold import diff, STEPS
import lookahead
import relay
import retained
import widening

BAR = tuple(product(range(3), range(2), (0,)))


@cache
def locations(phase, a, b):
    left = (phase*(a-1), 0, 0)
    right = (phase*(b-1), 0, 1)
    lane = relay.join(left, right, (2*phase-1, 0, 0))
    one, two, three = [widening.routing(left, right, k, lane) for k in (1, 2, 3)]
    assert two[0] == three[0]
    return one[0], two[0], two[-1], three[-1]


@cache
def count(x, sites, z):
    return sum(diff((i, j, z), x) in STEPS for i, j, _ in sites)


@cache
def base(x):
    return sum(count(x, BAR, z) for z in (-1, 0, 1, 2))


def bonus(phase, i, j):
    """Contact bonuses for the pair 00, 01, 10. Ignore pair 11."""
    _, a, _, e = lookahead.catalogue()[i]
    _, b, _, f = lookahead.catalogue()[j]
    u, v, w, s = (base(x)+count(x, e[1-phase], 0)+count(x, f[phase], 1)
                  for x in locations(phase, a, b))
    return u-2, v-1, min(w, s)-1


@cache
def boosted(phase, j):
    ordinary = lookahead.credit(phase, j, True)
    extra = [bonus(phase, i, j) for i in range(retained.N)]
    assert all(0 <= v <= 10 for row in extra for v in row)
    return tuple(bytes(x+y for x, y in zip(ordinary, vec)) for vec in zip(*extra))


def credit(pair, phase, j, growth):
    assert growth
    return boosted(phase, j)[pair]


CREDITS = tuple(partial(credit, pair) for pair in range(3))


def choose(positions, t):
    pair = 2*(positions[t] > positions[t-1]+1)+(positions[t+1] > positions[t]+1)
    return CREDITS[pair] if pair < 3 else None


def plan(positions, *, recover=True):
    if len(positions) < 3:
        return (0, [], []) if recover else 0
    index = retained.starts(positions)
    kw = dict(growth=True, moves=endpoint_bonus.moves, triples=crossing.triples(positions),
              bridge_credit=choose)
    values = retained.layer(positions, index, 0, None, **kw)
    if not recover:
        return values[0][0][0]-2
    return retained.trace(positions, index, [values], **kw)


def direct(word):
    if word.count('H') < 1000:
        raise ValueError('Use at least 1000 H residues')
    return widening.guarded_strip(word, optimizer=plan, builder=crossing.path)
