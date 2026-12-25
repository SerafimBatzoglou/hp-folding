
"""Cubic geometry, integer game checks and physical tests for ARCHES.md."""
from itertools import product
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

from arches import (COUNT, MOVES, ROWS, SIZE, WIDTH, arches, build, credit, layer,
                    plan)
from patterns import adj, crossing, edges, fcc
from pivot import turn
from relay import join
from terrace_checks import check
from two_ends import expand
from walk_checks import DELTAS, audit

if not __debug__:
    raise RuntimeError('Use assertions')

BAR = tuple(product(range(3), range(2), (0,)))
IDS = [0]+MOVES


def hits(s, t):
    return sum(adj(x, y) for x in s for y in t)


def geometry():
    assert len(ROWS) == 317 and len(IDS) == len(set(IDS)) == 611
    assert max(SIZE) == 24 and min(SIZE) == 3
    shapes, index, refs = [], {}, [[], []]
    rays = 0
    for p in (0, 1):
        for j in IDS:
            a = abs(j)
            w, k, m = WIDTH[a], SIZE[a], COUNT[a]
            path, lanes = layer(j, p, 0)
            assert len(path) == len(set(path)) == k and w in (3, 4)
            assert (path[0], path[-1]) == ((p*(w-1), 0, 0), ((1-p)*(w-1), 0, 0))
            assert {x for x, y, _ in path if not y} == set(range(w))
            assert all(z == 0 and y <= 0 for _, y, z in path)
            mask = [True]*(m if j else 2)+[False]*(k-1-m if j else 0)
            assert [s is not None for s in lanes] == (mask if j >= 0 else mask[::-1])
            rays += 2*check(path, lanes, 0)
            u = tuple(sorted(set(path)-set(BAR)))
            if u not in index:
                index[u] = len(shapes)
                shapes.append(u)
            refs[p].append(index[u])
    assert len(shapes) == 353 and set(refs[0]) == set(refs[1])
    assert all(refs[p][i] == 0 for p in range(2) for i in [0])
    print('rows', len(ROWS)-1, 'moves', len(IDS), 'ray checks', rays)
    # The incoming and outgoing links at a row occupy the two exterior
    # half lines. Check both phase choices, including a decrease of width.
    for p, w, v in product(range(2), (3, 4), (3, 4)):
        if p and w < v:
            continue
        a, b = (p*(w-1), 0, 0), (p*(v-1), 0, 1)
        seam = join(a, b, (2*p-1, 0, 0))
        assert adj(a, b) and check([a, b], [seam]) == 1
        assert seam[1:] == (((w if p else -1), 0, 0), ((v if p else -1), 0, 1),
                            (2*p-1, 0, 0))

    # Generate the inter-level incidence matrix in even-sum coordinates.
    def up(q):
        return {(x+a, y+b, z+c) for x, y, z in map(fcc, q) for a, b, c in DELTAS}

    top = [set(fcc((x, y, 1)) for x, y, _ in q) for q in shapes]
    mat = []
    for q in shapes:
        contacts = [up([x]) for x in q]
        mat.append([sum(len(s & t) for s in contacts) for t in top])
    assert edges(BAR) == 9 and crossing(BAR, BAR) == 13
    base, widths = [], []
    for q in shapes:
        base.append(11-(len(q)+3)+edges(BAR+q)-9+crossing(BAR, q)+crossing(q, BAR))
        widths.append(3+int((3, 0, 0) in q))
    assert max(crossing(BAR, u) for u in shapes) == 3
    assert max(crossing(u, BAR) for u in shapes) == 1
    assert refs[0][IDS.index(18)] == refs[1][IDS.index(18)]
    assert SIZE[18] == 18 and COUNT[18] == 0 and WIDTH[18] == 4
    assert credit(0, 18, 18) == credit(1, 18, 18) == 69
    assert credit(0, 0, 18) == 33

    losses = {}
    for t in set(SIZE):
        for x in (2, 3):
            a, b = (x, 0, 0), (2, 1, 0)
            cap, lanes = turn(a, b, t, 1)
            assert len(cap) == len(set(cap)) == t
            assert check([a]+cap+[b], lanes) == t+1
            assert cap[0] == (2, 0, 1) and cap[-1] == (2, 1, 1)
            assert all(z >= 1 for _, _, z in cap)
            assert lanes[0][1:] == ((x+1, 0, 0), (3, 0, 1), (1, 0, 0))
            assert lanes[-1][1:] == ((3, 1, 1), (3, 1, 0), (1, 0, 0))
            assert all(a[2] >= 1 and b[2] >= 1 and u[2] >= 0 for _, a, b, u in lanes[1:-1])
        e = edges(tuple(cap))+hits(cap, BAR)
        below = [crossing(q, BAR)-hits(q, cap) for q in shapes]
        above = [crossing(BAR, q)-hits([(2-x, 1-y, z) for x, y, z in q], cap)
                 for q in shapes]
        losses[t] = max(
            base[j]+t-e
            + max(mat[i][j]+a for i, a in enumerate(below) if widths[i] >= widths[j])
            + max(mat[j][k]+b for k, b in enumerate(above))
            for j, q in enumerate(shapes) if len(q)+3 == t)

    deletion = []
    for d in range(12):
        lost = [(x if z % 2 == 0 else 2-x, 1, z) for i in range(d) for z, x in [divmod(i, 3)]]
        cover = set(product(range(3), range(2), range(5)))-set(lost)
        cover.update((3, 0, z) for z in range(5))
        z = (d+2)//3
        other = max(hits(lost, [(2-x, 1-y, z) for x, y, _ in q]) for q in shapes)
        deletion.append(edges(tuple(lost))+hits(lost, cover)+other)
    constant = 3*(13+4+max(losses.values())-1)+max(3*e-11*d for d, e in enumerate(deletion))
    print('turn', sorted(losses.items()), 'delete', deletion, 'C', constant, flush=True)

    output = [str(len(IDS))]
    for j in IDS:
        output.append(f'{SIZE[abs(j)]} {COUNT[abs(j)]*(1 if j >= 0 else -1)} {int(j == 18)}')
    for p in (0, 1):
        for i, a in zip(IDS, refs[1-p]):
            row = []
            for j, b in zip(IDS, refs[p]):
                v = None if p and widths[a] < widths[b] else base[b]+mat[a][b]
                assert credit(p, i, j) == v
                row.append(-1 if v is None else v)
            output.append(' '.join(map(str, row)))
            credit.cache_clear()
    return '\n'.join(output)+'\n', constant


CASES = (
    # Common suffix row, g-range, z-range, pad, minimum payment, last
    # credit, first crossing cost, constant, thresholds for l=0 and 6r.
    (-281, 13, 15, 17, 24, 1, 279, 40, 111, 8529, 31, 20),
    (-225, 11, 14, 16, 20, 2, 261, 35, 96, 8609, 33, 21),
    (-281, 14, 14, 14, 24, 1, 183, 40, 105, 8433, 47, 25),
    (-281, 14, 14, 17, 17, 1, 507, 34, 78, 7905, 16, 12),
    (-290, 14, 14, 21, 21, 1, 747, 51, 96, 8465, 12, 10),
)


def blocks():
    for b, u, v, d, e, pad, rate, last, first, cost, n, n6 in CASES:
        y, size = COUNT[-b], SIZE[-b]
        assert 1+y+pad == 9
        terms = []
        for g, z in product(range(u, v+1), range(d, e+1)):
            options = []
            for j in MOVES:
                if j < 0 or COUNT[j] != g-1-y or SIZE[j]+size != z+g or WIDTH[j] != 3:
                    continue
                a = 3*credit(1, b, j)-8*SIZE[j]
                h = 3*credit(0, j, b)-8*size
                options.append((16*(a+h)+66*g+27-52*(g+z), j, h,
                                3*(credit(1, b, j)-credit(1, 0, j))))
            terms.append(max(options))
        assert min(t[0] for t in terms) == rate
        assert max(t[2] for t in terms) == last and max(t[3] for t in terms) == first
        assert cost == 5661+52+16*(first+last+25*pad)
        assert n == (cost-1)//rate+1 and n6 == (cost-1)//(rate+162)+1
    print('five block certificates passed')


def backward(gs):
    # Direct string comparison and memoized continuation over exact lengths.
    from functools import cache
    flags = '00'+''.join(str(int(x > 0)) for x in gs)+'0'
    patterns = {}
    for j in MOVES:
        m, k = COUNT[abs(j)], SIZE[abs(j)]
        bits = '1'*m+'0'*(k-1-m)
        patterns[j] = bits if j > 0 else bits[::-1]

    @cache
    def menu(t):
        if len(flags)-t < 3:
            return ()
        return (0,)+tuple(j for j, b in patterns.items()
                          if t+len(b) < len(flags) and flags.startswith(b, t))

    @cache
    def f(t, phase, prev):
        best = 0
        for j in menu(t):
            b = credit(phase, prev, j)
            if b is not None:
                k = SIZE[abs(j)]
                best = max(best, 3*b-8*k+f(t+k, 1-phase, j))
        return best

    val = max(f(i, 0, 0)-25*(2-i) for i in range(3))
    f.cache_clear()
    return val


def samples(constant):
    from arches import sufficient
    rng = Random(162861)
    checks = 0
    pads = set()

    def trial(gs, compare=False, goal=False):
        nonlocal checks
        word = 'P'*7+'H'+''.join('P'*n+'H' for n in gs)+'P'*31
        rows, start, best = plan(gs)
        pads.add(start)
        h = len(gs)+1
        assert len(rows) % 4 == 3 and 0 <= sum(SIZE[abs(j)] for j in rows)-h-start <= 11
        assert best == sum(3*credit(t % 2, rows[t-1] if t else 0, j)-8*SIZE[abs(j)]
                           for t, j in enumerate(rows))-25*start
        if compare:
            assert best == backward(gs)
        got = audit(word, arches(word))
        g = sum(bool(n) for n in gs)
        assert 3*got >= 8*h+3*g+best-constant
        if goal:
            r = sum(bool(n) and not prev for prev, n in zip([0]+gs, gs))
            l = sum(n > 1 for n in gs)
            assert sufficient(word)
            assert 16*got >= 3*(20*h-8-2*g-3*(r+l))
        checks += 1

    for i in range(18):
        trial([rng.choice([0]*(i+1)+[1, 2, 3, 5, 40]) for _ in range(168+5*i)], True)
    for t in (0, 1, 2, 3):
        trial([t]*168, True)
    for t in range(12):
        gs = []
        for _ in range(8):
            gs.extend(rng.choice([1, 2, 5, 26, 71]) for _ in range(rng.randint(7, 15)))
            gs.extend([0]*rng.randint(14, 30))
        trial(gs, True)
    for _, u, v, d, e, _, _, _, _, _, n, n6 in CASES:
        for blocks_count, longs in ((n, 0), (n6, 6)):
            gs = []
            for i in range(blocks_count):
                group = [1]*rng.randint(u, v)
                for j in rng.sample(range(len(group)), longs):
                    group[j] = rng.choice([2, 3, 6, 25, 100])
                gs.extend(group+[0]*rng.randint(d, e))
            trial(gs, goal=True)
    for lo, hi, sep in [(7, 15, 20), (9, 13, 12), (13, 15, 15)]:
        gs = [0]*55
        while len(gs) < 1800:
            gs += [rng.choice([2, 3, 8]) for _ in range(rng.randint(lo, hi))]
            gs += [0]*rng.choice([sep, sep+1, 117])
        gs.extend([2]*hi+[0]*47)
        while sum(g > 1 for g in gs) < 519:
            gs += [5]*hi+[0]*sep
        trial(gs, goal=True)
    # Build the short proofs literally, exercising both nonzero cuts
    # even on inputs where the optimizer chooses a different alignment.
    for b, lo, hi, d, e, pad, _, _, _, _, n, _ in CASES:
        gs, rows = [], [0]*3
        for t in range(n):
            g, z = rng.randint(lo, hi), rng.randint(d, e)
            gs.extend([rng.choice([1, 2, 3, 8, 15]) for _ in range(g)]+[0]*z)
            rows.append(max((j for j in MOVES if j > 0 and WIDTH[j] == 3
                             and COUNT[j] == g-1-COUNT[-b] and SIZE[j] == g+z-SIZE[-b]),
                            key=lambda j: (credit(1, b, j)+credit(0, j, b), j)))
            if t+1 < n:
                rows.append(b)
        h = len(gs)+1
        while sum(SIZE[abs(j)] for j in rows) < h+pad or len(rows) % 4 != 3:
            rows.append(0)
        pts, lanes = build(rows)
        word = 'H'+''.join('P'*g+'H' for g in gs)
        walk = expand(pts[pad:pad+h], lanes[pad:pad+h-1], gs)
        score = audit(word, walk)
        g, l = sum(bool(i) for i in gs), sum(i > 1 for i in gs)
        assert 16*score >= 3*(20*h-8-2*g-3*(n+l))
        pads.add(pad)
        checks += 1
    print(checks, 'physical walks, 34 backward optimizations, pads', sorted(pads))
    assert pads == {0, 1, 2}


if __name__ == '__main__':
    data, c = geometry()
    assert c == 359 and 16*c-83 == 5661
    blocks()
    home = Path(__file__).resolve().parent
    with TemporaryDirectory(dir=home) as tmp:
        exe = Path(tmp)/'game'
        run(['clang++', '-std=c++17', '-O3', '-Wall', '-Wextra',
             str(home/'arches_game.cpp'), '-o', str(exe)], check=True)
        run([str(exe)], input=data, text=True, check=True)
    samples(c)
