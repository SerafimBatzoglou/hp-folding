"""Rebuild vacancies and whole-run repairs from FCC adjacency and path components."""

from collections import Counter
from itertools import groupby, product
from random import Random

import diagonal_checks
import diagonal_ratio
import duet
import lift_checks
import release
import slide
import trio
import vacancy
from patterns import adj, fcc
from release_checks import read
from slide_checks import edges, neighbors
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Use assertions')


def classify(gs, parity):
    d, m, _, _ = read(gs, parity)
    q = 1-2*parity
    order = range(len(gs))[::q]
    a = [list(run) for b, run in groupby(order, key=m.__contains__) if b]
    lengths = {}
    for b, run in groupby(order, key=d.__contains__):
        if b:
            seq = list(run)
            lengths[seq[0]] = len(seq)
    t = {run[0] for run in a if gs[run[0]] == 1}
    safe = {i for i in m if gs[i]}-lengths.keys()-t
    return d, m, lengths, t, safe, a


def counts():
    total = Counter()
    for n in range(1, 11):
        for gs in product(range(3), repeat=n):
            data = vacancy.masks(gs)
            r = sum(k for k, _ in groupby(gs, key=bool))
            for parity, q in enumerate((1, -1)):
                d, m, runs, t, safe, groups = classify(gs, parity)
                f = runs.keys()
                s = {i for i in f if 0 <= i+q < n and gs[i+q] == 1}
                v = gs.count(2)-len(d)
                p = len(d)-len(runs)
                follow = sum(0 <= i+q < n and gs[i+q] == 2 and i+q not in d for i in d)

                def check(k, expected):
                    assert expected == {i for i, u in enumerate(data[parity][0][k]) if u}

                check(vacancy.SAFE, safe)
                check(vacancy.LONG, f-s-{n-1 if parity == 0 else 0})
                assert len(safe) >= len(m)-r-len(f)-v
                e = Counter(runs.values())
                for j in range(1, 7):
                    rhs = j*len(d)-(j+1)*p-j*follow
                    assert j*len(s)+sum((j+1-k)*e[k] for k in range(2, j+1)) >= rhs-j
                    if j == 1:
                        continue
                    early = {i for g in groups for i in g[:1-j]}
                    check((duet.TWO, trio.THREE, vacancy.FOUR, vacancy.FIVE, vacancy.SIX)[j-2],
                          {i for i, size in runs.items() if size == j})
                    if j % 2:
                        check(trio.BLOCK if j == 3 else vacancy.LIFT5, f & early)
                        check(trio.SHORT if j == 3 else vacancy.SHORT5, t & early)
                        assert len((f | t)-early) <= (j//2)*len(groups)+1
                    else:
                        check((duet.WALL, vacancy.WALL4, vacancy.WALL6)[j//2-1], safe & early)
                        assert len(safe & early) >= len(m)-j*r-len(f)-v
                total.update(e)
            total['lists'] += 1
    print('Ternary lists and runs', dict(total), flush=True)


def physical(gs, w, t, off, data, ref, stats):
    pts, base, special = vacancy.plan(gs, w, t, off, data)
    slots, spare, pairs = base
    index = {}
    for i, (a, b) in enumerate(zip(pts, pts[1:])):
        if a[1:] == b[1:]:
            y, z = a[1:]
            x, = (x for x in (a[0], b[0]) if all(adj(p, (x, 3*y-1, z)) for p in (a, b)))
            index[x, y, z] = i
    outside = gain = 0
    holes = set()
    n = len(off)//2
    for (x, y, z), i in index.items():
        u, q = 2*y-1, (-1)**z
        dest = x, y, z-u
        if not t+2 <= x <= w-t-3 or dest not in index:
            outside += int(gs[i] >= 2 and i not in spare and i not in special)
            continue
        _, m, runs, *_ = ref[z % 2]
        if i not in runs:
            continue
        _, active, first, fresh, safe, _ = ref[1-z % 2]
        length, j = runs[i], index[dest]
        inner = 2 <= z < n-2
        if (inner and gs[i+q] == 1 and j in first and gs[j-q] >= 2 and
                index[x, y, z-2*u] in ref[z % 2][4]):
            assert min(j, j-q) in pairs and dest == pts[min(j, j-q)+1]
            assert min(i, i+q) not in pairs and spare[i][0] == slots[i+q]
            assert special[i+q] == [dest] and dest not in holes
            holes.add(dest)
            charge = 1
            near = set(neighbors((x, y, z)))
            for a, b, c in product(range(x-1, x+2), (0, 1), range(z-1, z+2)):
                if fcc((a, b, c)) not in near or index[a, b, c] not in ref[c % 2][2]:
                    continue
                if b == y and c == z+u:
                    charge += 1+int(x == a)
                if b != y and index[a, b, c+u] in ref[(c+u) % 2][1]:
                    charge += 1
            gain += 14-2*charge
            stats['face', y] += 1
            stats['parity', z % 2] += 1
        if not 2 <= length <= 6 or not t+2 <= x-(length-1)*u <= w-t-3:
            continue
        if not all(index[x-k*u, y, z-u] in active for k in range(length)):
            continue
        if length % 2:
            if not inner:
                continue
            if j in fresh:
                assert i in special
            elif j in first and {index[x, y, z-2*u], index[x+u, y, z-2*u]}.isdisjoint(m):
                assert i in spare and j in special
            else:
                continue
        elif j not in safe:
            continue
        for k in range(length % 2, length, 2):
            assert min(i+k*q, i+(k+1)*q) in pairs
        gain += 5
        stats[length] += 1
    prior = lift_checks.evaluate(release.terms, w, t, off, release.masks(gs))
    loss = lift_checks.evaluate(vacancy.terms, w, t, off, data)
    assert loss == prior-gain
    lead, tail = 3, 7
    word = 'P'*lead+'H'+''.join('P'*m+'H' for m in gs)+'P'*tail
    walk = slide.build(lead, gs, tail, pts, base, special)
    score = audit(word, walk)
    assert 2*(edges(pts)-gs.count(0)-score) <= loss+18*outside
    stats.update(walks=1, holes=len(holes), multiple=int(len(holes) > 1))
    return loss


def physical_cases():
    rng = Random(467)
    stats = Counter()
    for b in range(240):
        t = rng.randint(1, 4)
        w, n = rng.randint(2*t+12, 36), rng.randint(6, 12)
        h = 2*w*n+rng.randrange(2*w)
        gs = []
        if b % 3 == 0:
            gs = [rng.choice((0, 0, 0, 1, 1, 2, 3, 4, 7, 16)) for _ in range(h-1)]
        else:
            while len(gs) < h-1:
                gs.extend([0]*rng.randrange(5)+[1]+[rng.randint(2, 12)]*rng.randint(1, 6)+[1, 1])
            gs = gs[:h-1]
        data = vacancy.masks(gs)
        ref = [classify(gs, p) for p in (0, 1)]
        for off in ([rng.randrange(t) for _ in range(2*n)],
                    slide.choose(data, w, t, n, vacancy.terms, arity=5)):
            physical(gs, w, t, off, data, ref, stats)
    print('Physical walks', dict(stats), flush=True)
    assert min(stats[k] for k in ('multiple', ('face', 0), ('face', 1), ('parity', 0),
                                  ('parity', 1), 2, 3, 4, 5, 6)) > 0
    w, t, n = 16, 2, 5
    rng = Random(7)
    gs = [rng.choice((0, 1, 1, 1, 2, 3, 7)) for _ in range(2*w*n-1)]
    data = vacancy.masks(gs)
    ref = [classify(gs, p) for p in (0, 1)]
    stats.clear()
    values = {o: physical(gs, w, t, o, data, ref, stats) for o in product(range(t), repeat=2*n)}
    choice = tuple(slide.choose(data, w, t, n, vacancy.terms, arity=5))
    for j, b in enumerate(choice):
        sums = [sum(val for o, val in values.items() if o[j] == u) for u in range(t)]
        assert b == sums.index(min(sums))
        values = {o: val for o, val in values.items() if o[j] == b}
    print('Exhaustive offsets', dict(stats), flush=True)
    assert stats['holes'] > 0
    for word in ('', 'PPPPPP', 'HPHPPHHPPPHHH', 'HHPPHPPHPHPHHH'*12):
        path = vacancy.solve(word)
        assert audit(word, path) == vacancy.score(word, path)
    print('Whole solves', 4, flush=True)


if __name__ == '__main__':
    counts()
    physical_cases()
    assert diagonal_ratio.check(14) == diagonal_checks.second(14)
    print('Independent dual sums agree')
