"""Cubic-coordinate, threshold and independent rational checks for SHELF."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product, groupby
from random import Random

import diagonal_checks
import diagonal_ratio
import shelf
from patterns import adj, check_path, fcc
from walk_checks import DELTAS, audit

if not __debug__:
    raise RuntimeError('Use assertions')

BETA = {2: 42, 3: 99, 4: 164, 5: 245, 6: 345, 7: 486, 8: 651}


def geometry():
    count = 0
    for k, maximum in BETA.items():
        c = 12*k-3
        costs = []
        for length in range(2*k):
            loss = c*length
            if length >= k:
                for dx, side in product((-1, 1), repeat=2):
                    p = shelf.patch(0, 0, dx, side, k, length)
                    check_path(p)
                    edge = k if side > 0 else 1-k
                    assert len(p) == length and p[0] == (0, edge, 0) and p[-1] == (dx, edge, 0)
                    full = {(x, edge-i*side, 0) for i in range(k) for x in (0, dx)}
                    assert set(p) <= full
                    holes = full-set(p)
                    pairs = sum(adj(a, b) for a, b in combinations(holes, 2))
                    assert pairs == max(0, 2*len(holes)-3)
                    loss = min(loss, (24*k-c)*len(holes)-2*k*pairs)
                    count += 1
            costs.append(loss)
            assert loss == shelf.residue(k, length)[0]
        assert max(costs) == maximum
    print('Partial tiles', count, flush=True)


def counts(word):
    runs = [len(list(xs)) for c, xs in groupby(word) if c == 'H']
    gs = word.strip('P').split('H')[1:-1]
    g = sum(bool(m) for m in gs)
    r = sum(flag for flag, _ in groupby(map(bool, gs)))
    l = sum(len(m) > 1 for m in gs)
    return (sum(runs), g, r, l), runs


def direct(word, k, w, report):
    path = shelf.pack(word, k, w)
    actual = audit(word, path)
    (h, g, r, l), runs = counts(word)
    assert (h, g, r, l) == shelf.stats(word)
    assert sum(a > 1 for a in runs) <= r+1
    c = 12*k-3
    loss = sum(shelf.residue(k, n % (2*k))[0] for n in runs)
    assert loss <= c*(g-r)+BETA[k]*(r+1)
    ts = list(shelf.tiles(word, k))
    assert sum(b-a for a, b in ts) <= h
    assert 2*k*len(ts) <= h+k*(r+1)
    # Find all sites inside the prism including the crossing, using
    # their physical positions, without calling pieces or reading turn indices.
    if len(ts) >= 4:
        n, extra = divmod(len(ts)-2, 2)
        height = (n+w-1)//w
        prism = {(x, y, z) for x in range(2*w) for y in range(1-k, k+1)
                 for z in range(1, height)}
        right = height % 2
        d = 2*(n-(height-1)*w)
        low = 2*w-d if right else 0
        prism.update((x, y, 0) for x in range(low, low+d) for y in range(1-k, k+1))
        prism.update((2*w, y, height-1) for y in range(1-k, k+1))
        inside = {p for p in path if p in prism}
        assert all(c == 'H' for c, p in zip(word, path) if p in prism)
        assert len(prism) == 4*k*n+2*k
        assert len(inside) == 2*k+sum(j-i for i, j in ts[:n]+ts[-n:])
        done = report[('cubic', k)]
        mixed = len(ts) > 18 and len({b-a for a, b in ts}) > 1
        if done < 325 and ('P' in word or done < 25) and (done < 150 or mixed):
            for sites in (prism, inside):
                points = {fcc(p) for p in sites}
                edges = sum((x+i, y+j, z+a) in points for i, j, a in DELTAS
                            if (i, j, a) > (0, 0, 0) for x, y, z in points)
                bound = c*(4*k*n)-2*k*((6*k-1)*(2*w+height)-(6*k-2))
                if len(sites) < len(prism):
                    bound -= sum(24*k*(2*k-(b-a))
                                 -2*k*max(0, 2*(2*k-(b-a))-3)
                                 for a, b in ts[:n]+ts[-n:])
                assert 2*k*edges >= bound
            report['cubic'] += 1
            report[('cubic', k)] += 1
        report['three' if extra else 'two'] += 1
    if h:
        height_bound = (h+k*(r+1)+4*k*w-1)//(4*k*w)
        exact = c*h-loss-2*k*((6*k-1)*(2*w+height_bound)+30*k-7)
        assert 2*k*(actual+h-1-g) >= exact
        if w == shelf.width(h, r, k):
            assert actual >= shelf.floor_score(h, g, r, k)
    report['direct'] += 1


def physical():
    rng = Random(4160967)
    report = Counter()
    for k in BETA:
        for n in range(4, 29):
            for w in range(1, 9):
                for g in (0, 1, 2, 3):
                    s = ('P'*g).join(['H'*(2*k)]*n)
                    direct(s, k, w, report)
        for i in range(420):
            unit = ['H'*rng.randrange(1, 5*k+1) for _ in range(rng.randint(0, 62))]
            word = 'P'*(i % 7)+''.join(run+'P'*rng.choice([1, 2, 3, 4, 7, 28, 51])
                                           for run in unit)+'P'*(i % 5)
            h, _, r, _ = shelf.stats(word)
            direct(word, k, shelf.width(h, r, k), report)
            if i % 6 == 0:
                word = word.strip('P')
            p = shelf.shelf(word, k, True)
            audit(word, p)
            if word:
                assert all(p[0][2] <= z <= p[-1][2] for _, _, z in p)
            report['local'] += 1
    print('Walk checks', {i: n for i, n in report.items() if isinstance(i, str)}, flush=True)


def thresholds():
    rows = [(120, 10, 120, 4, 4800), (130, 10, 130, 4, 6100),
            (120, 10, 0, 4, 7600), (130, 10, 0, 4, 11000),
            (150, 10, 0, 5, 30000), (160, 10, 0, 5, 70000),
            (170, 10, 0, 5, 360000), (150, 15, 120, 4, 40000),
            (150, 15, 0, 5, 500000), (160, 15, 120, 4, 135000),
            (120, 20, 0, 4, 52000)]
    for G, R, L, k, h in rows:
        g, r, l = (F(i, 1000) for i in (G, R, L))
        c = 6-F(3, 2*k)
        beta = F(BETA[k], 2*k)
        margin = (c-1)*(1-g)-(beta-c)*r-F(3, 4)*(5-g/2-3*(r+l)/4)
        left = margin*h+F(5, 2)-beta-30*k+7-3*(6*k-1)
        assert left > 0 and left**2 >= (6*k-1)**2*2*(F(h, k)+h*r+1)
        assert shelf.sufficient(h, int(g*h), int(r*h), int(l*h))
    print('Thresholds', len(rows), flush=True)


def whole():
    for s in ('', 'P'*120, 'H'*40, 'PHP'+'H'*77+'PP', ('H'*70+'PPH'*7)*7):
        p = shelf.solve(s)
        assert audit(s, p) == shelf.score(s, p)
    print('Whole solves', 5, flush=True)


if __name__ == '__main__':
    geometry()
    thresholds()
    physical()
    whole()
    assert diagonal_ratio.check(12) == diagonal_checks.second(12)
