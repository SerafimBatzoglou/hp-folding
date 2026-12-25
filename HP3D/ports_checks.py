"""Exhaustive checks on the clipped strip and independent rational proof replay."""

from collections import Counter
from functools import cache
from itertools import product
from random import Random

from diagonal_checks import second
from diagonal_ratio import check
from patterns import fcc
from pivot import turn, plan, build
from ports import bend, detour, ports, solve
from relay import row, join
from scales import join as combine
from switches import choose, shapes, switches
from two_ends import expand
from walk_checks import DELTAS, audit

if not __debug__:
    raise RuntimeError('Use assertions')

stats = Counter()


def adjacent(p, q):
    return tuple(x-y for x, y in zip(fcc(p), fcc(q))) in DELTAS


@cache
def trace(spec):
    """Union all short routes and both unbounded legs through |y|=35."""
    _, a, b, d = spec
    assert d[2] == 0
    assert max(abs(c) for pt in (a, b) for c in pt[:2]) <= 10
    if d[0]:
        left, right, u, v, axis = bend(a, b, d)
        cutoff = 2+len(left)+len(right)
    else:
        left, right, u, v, axis = [], [], a, b, d
        cutoff = 2
    assert axis in ((0, -1, 0), (0, 1, 0))
    assert (u[0], u[2]) != (v[0], v[2])
    assert max(abs(p[1]) for p in left+right+[u, v]) <= 33
    assert all((2*p[1]-1)*axis[1] > 0 or p[1] in (0, 1) for p in (u, v))
    occupied = set()
    for m in range(2, cutoff+4):
        walk = detour(m, spec)
        assert len(walk) == len(set(walk)) == m
        assert walk[0] == a and walk[-1] == b
        assert all(adjacent(p, q) for p, q in zip(walk, walk[1:]))
        if m < cutoff:
            assert all(abs(p[1]) <= 33 for p in walk)
        else:
            assert walk[len(left)] == u and walk[m-len(right)-1] == v
        occupied.update(walk)
        stats['lengths'] += 1
    for x, y, z in (u, v):
        for i in range(y, 36*axis[1], axis[1]):
            occupied.add((x, i, z))
    # All remaining legs run straight out, so any collision reaches this set.
    assert all(-65 <= x <= 65 for x, y, z in occupied)
    stats['lane shapes'] += 1
    return frozenset(occupied)


def witness(path, lanes, long=None, interior=False):
    used = set(path)
    assert len(path) == len(used) == len(lanes)+1
    for j, (a, b, spec) in enumerate(zip(path, path[1:], lanes)):
        if spec is None:
            assert adjacent(a, b)
            continue
        cells = set()
        if long is None or not long >> j & 1:
            p, = detour(1, spec)
            assert adjacent(a, p) and adjacent(p, b)
            cells.add(p)
        if long is None or long >> j & 1:
            assert adjacent(a, spec[1]) and adjacent(spec[2], b)
            cells.update(trace(spec))
        if interior:
            front = path[0][1] == 0
            assert all(abs(x) < 64 and (y < 0 if front else y > 1) for x, y, z in cells)
        assert used.isdisjoint(cells)
        used.update(cells)


def reflect(path, specs):
    def image(p):
        return 2-p[0], 1-p[1], -p[2]
    return [image(p) for p in path], [
        None if s is None else tuple(image(p) for p in s[:3])+(tuple(-i for i in s[3]),)
        for s in specs]


def geometry():
    # Both orientations on each of the two faces, including all typed witnesses.
    for j, (_, _, ordinary) in enumerate(shapes()):
        def trial(flags, long):
            local = choose(j, flags, long or 0)
            for phase in (0, 1):
                data = row(j, local, phase, 0, True)
                for path, specs in (data, reflect(*data)):
                    witness(path, specs, long, True)
                    stats['oriented rows'] += 1
        for word in ordinary:
            trial(word, None)
        for word in switches().get(j, ()):
            subset = word
            while True:
                trial(word, subset)
                if not subset:
                    break
                subset = (subset-1) & word
    for x, y, direction in [(0, 0, -1), (2, 2, 1), (3, 3, 1), (3, 2, 1)]:
        path = [(x, 0, 0), (y, 0, 1)]
        spec = [join(*path, (direction, 0, 0))]
        for a, s in ((path, spec), reflect(path, spec)):
            witness(a, s)
            assert all(y in (0, 1) or abs(x) == 64 for x, y, z in trace(s[0]))
            stats['joins'] += 1
    for x, size in product((2, 3), range(3, 15)):
        a, b = (x, 0, 4), (2, 1, 4)
        cap, lanes = turn(a, b, size, 5)
        witness([a]+cap+[b], lanes)
        for spec in (lanes[0], lanes[-1]):
            assert all(z != 4 or (y in (0, 1) and x >= 3) or x == 64
                       for x, y, z in trace(spec))
        stats['caps'] += 1
    print('Ladder and cap checks', dict(stats), flush=True)


def physical():
    rng = Random(5600)
    counted = Counter()
    for test in range(60):
        h = rng.randrange(299, 613)
        gs = rng.choices([0]*(test%17+1)+[1, 2, 3, 64, 96, 117, 127, 128, 129, 212], k=h-1)
        s = 'H'+''.join('P'*k+'H' for k in gs)
        walk = ports(s)
        value = audit(s, walk)
        assert all(walk[0][2] < z < walk[-1][2] for x, y, z in walk[1:-1])
        indices = [j for j, c in enumerate(s) if c == 'H']
        left, right = indices[100], indices[-101]
        middle = gs[100:-100]
        points, specs = build(middle, plan(middle)[0])
        old = expand(points[:len(middle)+1], specs[:len(middle)], middle)
        clipped = walk[left:right+1]
        assert value >= audit(s[left:right+1], clipped) == audit(s[left:right+1], old)
        assert [(z, y, x) for c, (x, y, z) in zip(s[left:right+1], clipped)
                if c == 'H'] == points[:len(middle)+1]
        counted.update(walks=1, residues=len(s))
    print('Guarded strip comparisons', dict(counted), flush=True)
    # Force a port on either side of an axial core and two adjacent ports.
    from borrow import borrow
    from diagonal import diagonal
    folds = [ports, ports, borrow, ports, lambda w: diagonal(w, 34, 6), ports]
    for r in range(3):
        s = 'PPP'+''.join('H'+'P'*rng.choice([0, 0, 1, 2, 23]) for _ in range(3120))
        indices = [i for i, c in enumerate(s) if c == 'H']
        it = iter(folds)
        total = []
        def one(word):
            path = next(it)(word)
            total.append(audit(word, path))
            return path
        assert audit(s, combine(s, indices, 512, one)) >= sum(total)
        assert len(total) == len(folds)
    print('Mixed joins', 3*5, flush=True)
    for s in ('', 'HPPH', 'PPP'+'HPPHPHHHH'*86+'PP'):
        walk = solve(s)
        from fold import score
        assert audit(s, walk) == score(s, walk)
    print('Complete solver tests', 3, flush=True)


if __name__ == '__main__':
    assert check(2) == second(2)
    print('Independent rational comparison agrees', flush=True)
    geometry()
    physical()
