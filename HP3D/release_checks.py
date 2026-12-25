"""Reconstruct ownership, event costs and geometry independently of RELEASE."""

from collections import Counter
from itertools import product
from random import Random

import diagonal_checks
import diagonal_ratio
import lift
import lift_checks
import release
import slide
from patterns import adj, fcc
from slide_checks import edges, neighbors, reference, sample
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Use assertions')


def read(gs, parity):
    d, active = reference(gs, parity)
    # Once the vertex cover of matched endpoints is specified, the
    # individual edges are forced from left to right on a path.
    matched = sorted(i for i in active-d if gs[i] != 1)
    assert len(matched) % 2 == 0
    owners = {}
    for a, b in zip(matched[::2], matched[1::2]):
        assert b == a+1 and (gs[a] == 0) != (gs[b] == 0)
        zero, long = (a, b) if gs[a] == 0 else (b, a)
        owners[zero] = long
    q = 1-2*parity
    eligible = {i: j for i, j in owners.items() if j+q not in d}
    return d, active, owners, eligible


def counts():
    total = bad = 0
    for n in range(1, 11):
        for gs in product(range(3), repeat=n):
            data = release.masks(gs)
            for p in (0, 1):
                q = 1-2*p
                d, active, owners, safe = read(gs, p)
                reverse = reference(gs, 1-p)[0]
                # Determine eligibility using only masks stable under cutting.
                stable = {i for i in active if not gs[i] and not
                          (i+2*q in d and 0 <= i+q < n and gs[i+q] >= 2 and i+q not in d)}
                assert stable == safe.keys()
                for k, delta in ((release.BEFORE, -q), (release.AFTER, q)):
                    marked = {i for i, b in enumerate(data[p][0][k]) if b}
                    assert marked == {i for i, j in safe.items() if j-i == delta}
                for i in owners.keys()-safe.keys():
                    j = owners[i]
                    assert j+q in reverse and j not in reverse
                    bad += 1
            total += 1
    print(total, 'lists,', bad, 'excluded owners across both orders', flush=True)


def geometry(gs, w, t, off, data, refs, stats):
    n = len(off)//2
    pts, base, special = release.plan(gs, w, t, off, data)
    slots, spare, pairs = base
    old = lift.plan(gs, w, t, off, data)
    assert old[2] == special and pts == old[0]
    index = {}
    loc = {}
    for i, (a, b) in enumerate(zip(pts, pts[1:])):
        if a[1:] == b[1:]:
            y, z = a[1:]
            x, = (x for x in (a[0], b[0]) if adj(a, (x, 3*y-1, z)) and adj(b, (x, 3*y-1, z)))
            index[x, y, z] = i
            loc[i] = x, y, z

    def start(i):
        z = loc[i][2]
        d = refs[z % 2][0]
        return i in d and i-(-1)**z not in d

    changed, gain, outside = set(), 0, 0
    for (x, y, z), i in index.items():
        u = 2*y-1
        if not t+2 <= x <= w-t-3 or (x, y, z-u) not in index:
            if gs[i] > 1 and i not in old[1][1] and i not in special:
                outside += 1
            continue
        if not 2 <= z <= n-3 or not start(i):
            continue
        zero = index[x, y, z-u]
        owner = refs[(z-u) % 2][3].get(zero)
        if owner is None:
            continue
        target = index[loc[owner][0], y, z-2*u]
        if target in refs[z % 2][1]:
            continue
        assert i not in changed and owner not in changed
        changed.update((i, owner))
        assert i not in old[1][1] and old[1][1][owner][0] == slots[zero]
        assert spare[i][0] == slots[zero] and spare[owner][0] == slots[target]
        assert i-z % 2 in old[1][2] and i-z % 2 not in pairs
        assert not start(zero) and not start(index[x+u, y, z-u])
        single = gs[i+(-1)**z] == 1
        charge = 0
        near = set(neighbors((x, y, z)))
        for a, b, c in product(range(x-1, x+2), (0, 1), range(z-1, z+2)):
            if fcc((a, b, c)) not in near or not start(index[a, b, c]):
                continue
            if b == y and c == z+u:
                charge += 1+int(a == x and single)
            if b != y and index[a, b, c+u] in refs[(c+u) % 2][1]:
                charge += 1
        gain += (14 if single else 9)-2*charge
        stats['face', y] += 1
        stats['parity', z % 2] += 1
        stats['owner before', loc[owner][0] == x+u] += 1
        stats['owner consumed'] += owner in pairs or owner-1 in pairs
        stats['single partner', single] += 1
    changed_keys = {i for i, a in spare.items() if old[1][1].get(i) != a}
    assert changed_keys == changed and old[1][1].keys() <= spare.keys()
    initial = lift_checks.evaluate(lift.terms, w, t, off, data)
    current = lift_checks.evaluate(release.terms, w, t, off, data)
    assert current == initial-gain
    lead, tail = 7, len(gs) % 17
    word = 'P'*lead+'H'+''.join('P'*a+'H' for a in gs)+'P'*tail
    path = slide.build(lead, gs, tail, pts, base, special)
    score = audit(word, path)
    assert 2*(edges(pts)-gs.count(0)-score) <= current+18*outside
    stats.update(walks=1, releases=len(changed)//2, coexist=int(bool(special) and bool(changed)),
                 multiple=int(len(changed) > 2))
    return current


def physical():
    rng = Random(661)
    stats = Counter()
    for i in range(200):
        t = rng.randint(1, 5)
        w = rng.randint(2*t+6, 35)
        n = rng.randint(6, 10)
        h = 2*w*n+rng.randrange(2*w)
        gs = sample(rng, h, i)
        if i % 3:
            gs = [rng.choice((0, 0, 0, 0, 1, 2, 3, 5, 14)) for _ in range(h-1)]
        data = release.masks(gs)
        refs = [read(gs, p) for p in (0, 1)]
        for off in ([rng.randrange(t) for _ in range(2*n)],
                    slide.choose(data, w, t, n, release.terms, arity=5)):
            geometry(gs, w, t, off, data, refs, stats)
    w, t, n = 13, 2, 5
    gs = [rng.choice((0, 0, 0, 1, 2, 3, 4)) for _ in range(2*w*n-1)]
    data = release.masks(gs)
    refs = [read(gs, p) for p in (0, 1)]
    values = {off: geometry(gs, w, t, off, data, refs, stats)
              for off in product(range(t), repeat=2*n)}
    choice = tuple(slide.choose(data, w, t, n, release.terms, arity=5))
    assert values[choice]*len(values) <= sum(values.values())
    for j, b in enumerate(choice):
        selects = [sum(val for k, val in values.items() if k[j] == u) for u in range(t)]
        assert b == selects.index(min(selects))
        values = {k: val for k, val in values.items() if k[j] == b}
    print('Cubic checks', dict(stats), flush=True)
    for key in ('face', 'parity', 'owner before', 'single partner'):
        assert min(stats[key, v] for v in (0, 1)) > 0
    assert min(stats[k] for k in ('coexist', 'multiple', 'owner consumed')) > 0
    for h in (0, 48, 120):
        word = 'PP'+('H' if h else '')+''.join('P'*m+'H' for m in sample(rng, h, 3))+'PP'
        assert audit(word, release.solve(word)) >= 0
    print('Full portfolio checks', 3, flush=True)


if __name__ == '__main__':
    assert diagonal_ratio.check(11) == diagonal_checks.second(11)
    print('Independent rational minimum agrees', flush=True)
    counts()
    physical()
