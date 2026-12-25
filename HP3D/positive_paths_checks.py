"""Cubic audits and exhaustive conditional-mean tests for POSITIVE_RETURNS."""
from collections import Counter
from itertools import product
from random import Random
import sys

from odd_slab_checks import adjacent, lift
import positive_returns as alg
import three_routes_checks
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Enable assertions')


def compare(k, plus, hh, ok):
    down = ok(-1) and ok(-2)
    center = ok(-1) and ok(1) and ok(2) and ok(3)
    up = all(ok(i) for i in range(1, 5))
    extra = max(0, (k-5)//2)
    paid = 2*ok(1 if plus else -1)
    if hh and not plus:
        paid += ok(-1)+ok(-1, 3)
    if down:
        paid = max(paid, 4+ok(-1, 3)+extra*all(ok(-i) for i in range(3, 9)))
    if up:
        paid = max(paid, 6+ok(1, 3)+extra*(ok(5) and ok(6)))
    if k >= 13 and (down or center or up):
        paid = max(paid, (k-3)//2)
    return paid


def patches():
    rng = Random(31122)
    counts = Counter()
    for p, q in product(range(1, 4), repeat=2):
        if abs(p-q) > 1:
            continue
        for k in range(4, 45):
            for index in range(24):
                gaps = [rng.choice((1, 1, 2, 4, 5, 23)) for _ in range(k+1)]
                if index < 8:
                    gaps[0] = gaps[-1] = 1
                if index in (1, 2, 3):
                    gaps[(index-1)*k//2] = 1000
                word = 'P'*gaps[0]
                for t in gaps[1:]:
                    word += ('HH' if index == 0 else 'H' if index == 4
                             else rng.choice(('H', 'HH')))+'P'*t
                for style in (['front', 'deep'] if k >= 7 else ['front']):
                    path = alg.patch(p, q, word, style)
                    val = audit('P'+word+'P', [(0, p-1, 0)]+path+[(1, q-1, 0)])
                    for x, y, z in path:
                        assert x in (0, 1)
                        if not z:
                            assert y >= (q if x else p)
                        else:
                            assert 1 <= z <= (4 if style == 'deep' else 2) and y >= 3
                    donor = [lift(x, 2, z) for z in (1, 2) for x in (0, 1)]
                    beads = [lift(*a) for a, c in zip(path, word, strict=True) if c == 'H']
                    val += sum(adjacent(y, v) for y in beads for v in donor)
                    bound = 6+((k-5)//2 if style == 'deep' else 0)
                    assert val >= bound
                    assert val+sum(adjacent(y, lift(2, 2, 1)) for y in beads) >= bound+1
                    counts[style] += 1
    print('Joins', dict(counts), flush=True)


if __name__ == '__main__':
    if '--local' in sys.argv:
        patches()
    else:
        three_routes_checks.physical(alg, nested=True, streaks=True, custom=compare)
