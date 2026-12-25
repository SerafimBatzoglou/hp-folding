"""Cyclic and pointwise upper certificates, arbitrary template recognition, real walks."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from coupled_checks import observations, totals
from fold import score
import forced_ratio as fr
import forced_replay
import octahedral
from relay import values
import retained
from shortcut_ratio import tighten
from skip_checks import chain
import skip_strip
import template_strip as alg
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Use assertions')

GAPS = [0]*29 + list(map(int, '100122222022222101'))


def relaxation():
    expected = (47, 14, 4, 9, 1, 14, 0, 2, 6, 6)
    assert totals(observations(GAPS*3)[47:94]) == expected
    assert totals(observations(GAPS[::-1]*3)[47:94]) == expected
    y = list(map(F, ('1 9/47 15/47 4/47 1/47 7/47 135/2209 105/2209 '
                     '15/2209 28/2209 60/103823 0 0 0 6/2209 163/47 163/47 0').split()))
    spec = (None, 75000, ((710, 274, 82), (736, 350, 109), (704, 243, 192),
                         (712, 272, 112), *skip_strip.RATES[1:]))
    box = [(a, a) for a in y[1:6]]
    assert tighten(box) == box
    assert all(l <= a <= u for a, (l, u) in zip(y[6:], fr.LIMITS, strict=True))
    table, _ = fr.program(box, contour=True)
    e, _, m, r, v, _, _, _, V, *_, q, diff = fr.BASIS
    table.append(2*r-v)
    for a, b, c in spec[2]:
        table.append(q-(a*e-(b-200)*(m-v)-c*r)/200)
    table.extend((r+v-diff-2*V/y[2], 2*v-diff-2*V/y[2]))
    assert len(table) == 530
    u = 5*47-7-F(3*14, 4)-F(57*10-69*4-12*14, 8500)
    assert u == F(462156, 2125)
    gap = y[16]-3*u/(4*47)
    assert gap == -F(242, 99875) and 163/u == F(346375, 462156)
    for j, row in enumerate(table):
        slack = sum(a*b for a, b in zip(row, y, strict=True))
        assert slack >= 0, j
        rem = forced_replay.evaluate(y[1:], box, [(j, 10**10)], contour=True, strips=spec,
                                     coupled=True, consistency=True)
        assert rem == gap-slack, j
    print('All 530 forms twice, gap', gap, 'ratio', 163/u, flush=True)


def options(pattern, t, catalogue):
    # Work on distances in the original chain and remove one H at a time.
    pos = [0]
    for i in range(15):
        pos.append(pos[-1]+1+pattern[(t+i) % len(pattern)])
    moves = []
    for j, (k, masks) in enumerate(catalogue):
        for skip in range(k+1):
            length = k+bool(skip)
            sites = pos[:length+1]
            if skip:
                sites.pop(skip)
            inside = sum(1 << a for a in range(k-1) if sites[a]+1 < sites[a+1])
            if inside in masks:
                new = sum(a+1 < b for a, b in zip(sites, sites[1:]))
                old = sum(a+1 < b for a, b in zip(pos[:length], pos[1:]))
                moves.append((j, length, new-old))
    best = {}
    for j, length, eta in moves:
        best[j, length] = max(best.get((j, length), -2), eta)
    bits = sum((pattern[(t+i) % 47] > 0) << i for i in range(15))
    assert best == {(j, k): e for j, k, _, e in skip_strip.options(bits)}
    return moves, best


def cyclic(pattern, rate, start, cycle, rounds, price):
    catalogue = [(k, set(m)) for k, m in retained.catalogue()[:113]]
    data = [options(pattern, t, catalogue) for t in range(47)]
    credits = [values(p, True) for p in (0, 1)]
    # Backwards relaxation using only the best adjustment for each length.
    v = [[[0]*113 for _ in range(2)] for _ in range(47)]
    for _ in range(rounds):
        new = [[[0]*113 for _ in range(2)] for _ in range(47)]
        for t, (_, best) in enumerate(data):
            for p in range(2):
                dst = new[t][p]
                for (j, d), eta in best.items():
                    other = v[(t+d) % 47][1-p][j]+141*eta-(376+rate)*d
                    for i, b in enumerate(credits[p][j]):
                        if b is not None and other+141*b > dst[i]:
                            dst[i] = other+141*b
        v = new
    assert (max(max(a) for row in v for a in row), v[0][0][0]) == price
    # Independently check every arc, including all suboptimal skips.
    count = 0
    for t, (moves, _) in enumerate(data):
        for j, d, eta in moves:
            for p in (0, 1):
                next_price = v[(t+d) % 47][1-p][j]
                for i, b in enumerate(credits[p][j]):
                    if b is not None:
                        count += 1
                        cost = 47*(3*(b+eta)-8*d)-rate*d
                        assert v[t][p][i] >= cost+next_price
    # The cycles realize the upper bounds with no skips.
    t, p, i = start, 1, cycle[-1]
    excess = 0
    for j in cycle:
        k = catalogue[j][0]
        assert (j, k, 0) in data[t % 47][0]
        excess += 3*credits[p][j][i]-8*k
        t, p, i = t+k, 1-p, j
    assert (t, p, i, excess) == (start+47, 1, cycle[-1], rate)
    print('Cycle', rate, 'arcs', count, 'prices', price, flush=True)


def limits():
    relaxation()
    cyclic(GAPS, 68, 35, (0, 46, 82, 74, 81, 3), 23, (4158, 717))
    cyclic(GAPS[::-1], 71, 13, (1, 81, 90, 74, 1, 0), 27, (3813, 0))

def brute(gaps):
    """All retained subsequences, without the greedy scan."""
    best = {}
    n = len(gaps)
    pos = [0]
    for d in gaps:
        pos.append(pos[-1]+d+1)
    for k in range(3, n+2):
        for chosen in combinations(pos, k):
            s = ''.join('0' if i+1 == j else '1' for i, j in zip(chosen, chosen[1:]))
            if s[0] != '0' or s[-1] != '1':
                continue
            a = s.index('1')
            b = len(s)-s.rindex('0')-1
            if s == ('0'*a+'1'*b)*(len(s)//(a+b)):
                best[a, b] = max(best.get((a, b), 0), len(s)//(a+b))
    return best


def small():
    count = 0
    for n in range(10):
        for gs in product((0, 1), repeat=n):
            expected = brute(gs)
            for a, b in product(range(1, 5), repeat=2):
                assert alg.copies(gs, a, b) == expected.get((a, b), 0)
                count += 1
    print('Exhaustive template counts', count, flush=True)
    assert (2959*2705)//36+1 == 222336
    assert 139*97 < 5*2706 <= 140*97
    assert 7*350 < 2706 <= 8*350


def walks():
    rng = Random(47100)
    cases = []
    for n in (7, 8, 11):
        gs = GAPS*n
        assert alg.copies(gs) == n
        cases += [chain(gs), chain(gs[::-1])]
    # Mixtures with an average of 21 additional gaps, including all-zero pieces.
    for n in (10, 140):
        gs = []
        units = [([0]*30 if i % 5 < 2 else [1]*15) for i in range(n)]
        rng.shuffle(units)
        for unit in units:
            gs.extend([0]*29+unit)
        word = chain(gs)
        assert alg.number(word) >= n
        assert n != 140 or alg.sufficient(word)
        cases.append(word)
    for _ in range(120):
        n = rng.randrange(3, 24)
        gs = []
        for _ in range(n):
            gs.extend([0]*29)
            pairs = rng.randrange(7)
            chunks = [[rng.randrange(4), rng.randrange(4)] for _ in range(pairs)]
            chunks.extend([[rng.choice([1, 2, 31])] for _ in range(15-pairs)])
            rng.shuffle(chunks)
            for chunk in chunks:
                gs.extend(chunk)
        word = chain(gs)
        if rng.randrange(2):
            word = word[::-1]
        assert alg.number(word) >= n and alg.new_class(word)
        if len(cases) < 14:
            cases.append(word)
    for word in cases:
        assert alg.new_class(word)
        n = alg.number(word)
        path = alg.solve(word) if alg.sufficient(word) else alg.direct(word)
        value = audit(word, path)
        assert value == score(word, path) and value >= 185*n-168
        upper = octahedral.upper(word)
        if alg.sufficient(word):
            assert 4*value >= 3*upper
        print('Template walk', word.count('H'), n, value, upper, alg.sufficient(word), flush=True)
    for word in ('', 'P', 'H', 'HH', 'PPHHHPH', 'PPHPHPPHH'):
        path = alg.solve(word)
        assert audit(word, path) == score(word, path)


if __name__ == '__main__':
    limits()
    small()
    walks()
