"""Rebuild the strip menu, generate and replay WINDOW, and check the two tests."""

from collections import Counter
from io import StringIO
from itertools import product
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

from flank_checks import cubic
from pivot import pivot
from pivot_checks import forward
from relay import row, values
from switch_checks import witness
from switches import choose, shapes, switches
from walk_checks import audit
from window import PAIRS, bounds, cover, excess, paired, sufficient

if not __debug__:
    raise RuntimeError('Use assertions')

ROOT = Path(__file__).resolve().parent


def catalogue():
    paths = [[], []]
    masks = []
    stats = Counter()
    for j, (_, h, d) in enumerate(shapes()):
        extra = switches().get(j, set())
        assert not extra.intersection(d)
        masks.append(set(d) | extra)
        for bits in d:
            witness(j, bits, None, stats)
        for bits in extra:
            x = bits
            while True:
                witness(j, bits, x, stats)
                if not x:
                    break
                x = (x-1) & bits
        for p in (0, 1):
            points = row(j, choose(j, min(masks[j]), 0), p, 0, True)[0]
            assert len(points) == len(h)
            paths[p].append(points)
    assert sum(map(len, masks)) == 14545
    print('row witnesses', dict(stats), flush=True)
    costs, _ = cubic(paths)
    sizes = list(map(len, paths[0]))
    table = StringIO()
    print(len(masks), file=table)
    for k, words in zip(sizes, masks):
        print(k, len(words), *sorted(words), file=table)
    for p in (0, 1):
        for j, line in enumerate(values(p, True)):
            actual = [a[j] for a in costs[p]]
            assert actual == line
            print(*(-1 if b is None else b for b in actual), file=table)

    def reward(p, i, j):
        return 3*costs[p][i][j]-8*sizes[j]

    for i in (0, 33, 34):
        assert reward(0, i, 33) >= (14 if i else -16)
        assert reward(0, i, 0) == reward(1, 0, 0) == 0
    assert sizes[0] == 3 and masks[0] == set(range(4))
    for t, (i, j, lower, loss) in enumerate(PAIRS, 16):
        assert sizes[i]+sizes[j] == t and j in (33, 34)
        assert all(x in masks[i] for x in range(16))
        assert all(x << (sizes[j]-5) in masks[j] for x in range(16))
        for before in (0, 33, 34):
            assert reward(0, before, i)+reward(1, i, j) >= lower-(0 if before else loss)
    return table.getvalue()


def replay(spec):
    scratch = ROOT/'.scratch'
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=scratch) as tmp:
        gen, check, data = (Path(tmp)/s for s in ('search', 'replay', 'prices'))
        for exe in (gen, check):
            run(['clang++', '-std=c++17', '-Wall', '-Wextra', '-O3',
                 ROOT/f'window_{exe.name}.cpp', '-o', exe], check=True)
        with data.open('w') as out:
            run([gen], text=True, input=spec, stdout=out, check=True)
        run([check, data], text=True, input=spec, check=True)
        # Prices still have the right shape and are nonnegative.
        data.write_text('0 '*1610164)
        bad = run([check, data], text=True, input=spec, capture_output=True)
        assert bad.returncode == 2 and 'Unpaid continuation' in bad.stderr
        print('All-zero prices rejected', flush=True)


def arithmetic():
    assert 3741*5+4963+1097 == 24765
    assert 2*12383 >= 24765 > 2*12382
    assert 2+13*(2*17+135*4) < 24765
    assert 13*357 >= 3741+52*16+52
    assert 62*75 >= 3741+848
    for size, g in product(range(17, 21), (8, 9)):
        rest = 66*g+27-52*size
        assert rest+16*PAIRS[size-17][2] >= 95
        assert rest+16*PAIRS[size-16][2] >= 75
        assert rest+16*14 >= -261
    for h in range(17):
        for s in product(range(2), repeat=h):
            pos = [i for i, a in enumerate(s) if a]
            spans = []
            for i in pos:
                if spans and i-spans[-1][1] <= 7:
                    spans[-1][1] = i
                else:
                    spans.append([i, i])
            sizes = [b-a+1 for a, b in spans]
            direct = None if any(k > 9 for k in sizes) else (sum(sizes), len(sizes))
            assert cover(s) == direct
    assert cover([1]*9+[0]*6+[1]) is None
    assert cover([1]*9+[0]*7+[1]) == (10, 2)
    print('131071 short cluster tests', flush=True)


def physical():
    rng = Random(238561)
    stats = Counter()
    def trial(gs, kind, claimed=False, exact=False):
        s = 'P'*13+'H'+''.join('P'*a+'H' for a in gs)+'P'*19
        h = len(gs)+1
        lo, hi = bounds(s)
        g = sum(bool(t) for t in gs)
        l = sum(t > 1 for t in gs)
        r = sum(bool(a) and not b for a, b in zip(gs, gs[1:]+[0]))
        assert hi == (20*h-8-2*g-3*(l+r))//4
        if claimed:
            assert sufficient(s)
        if exact:
            M = forward(gs)
            assert M >= excess(gs)
            stats['forward'] += 1
        value = audit(s, pivot(s))
        assert lo <= value <= hi
        stats[kind] += 1
        stats['residues'] += len(s)
        if h > 5000 or kind == 'period':
            print(kind, h, lo, value, hi, flush=True)

    for copies in (13, 47):
        trial(([1, 2, 3, 1, 7, 1, 2, 1, 1]+[0]*8)*copies, 'period', True)
    for _ in range(6):
        gs = []
        for _ in range(62):
            group = [rng.choice([1, 2, 3, 31, 50]) for _ in range(9)]
            group[rng.randrange(9)] = 0
            gs.extend(group+[0]*rng.randint(8, 11))
        assert 16*paired(gs+[0])+66*8*62+27*62 >= 52*(len(gs)+1)+3741
        trial(gs, 'pairs', True)

    def sample(n, partial):
        gs = [0]*rng.randrange(3)
        while len(gs) < n:
            size = rng.randint(1, 9)
            group = [rng.choice([1, 2, 3, 8, 17, 24]) for _ in range(size)]
            if partial and size >= 3:
                group[rng.randrange(1, size-1)] = 0
            gs.extend(group+[0]*rng.randint(7, 20))
        return gs[:n]

    for t in range(20):
        gs = sample(100+t, t % 2)
        assert cover(gs) is not None
        trial(gs, 'variable', exact=True)
        trial([rng.randrange(4) for i in range(102+t)], 'arbitrary', exact=True)
    gs = [int(bool(t)) for t in sample(12382, False)]
    trial(gs, 'threshold', True)
    trial(sample(5200, True), 'clusters', True)
    assert not sufficient('H'*99) and bounds('PP') is None
    print(dict(stats), flush=True)


if __name__ == '__main__':
    arithmetic()
    replay(catalogue())
    physical()
