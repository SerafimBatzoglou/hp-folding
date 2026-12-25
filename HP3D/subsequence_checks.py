"""Cubic geometry, independent optimization, and the 45-gap obstruction."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random

import forced_ratio as fr
import forced_replay
import lookahead
import periodic_checks
import subsequence as alg
from contract import scan
from patterns import adj
from shortcut_ratio import tighten
from terrace_checks import check
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Leave assertions enabled')

PATTERN = (0,)*29+(1, 0)+(1,)*14
TYPED = (0,)*29+(1, 0)+(1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2)


def geometry(rows, credit):
    """Independently read the 22 interiors from the coordinates."""
    expected = {}
    for j in alg.SHORT:
        k, masks = rows[j]
        if j == 0:
            expected[j] = set(product((0, 1), repeat=2))
        elif j < 113:
            assert (0,)*(k-1) in masks
            expected[j] = {(0,)*(k-1)}
        else:
            assert len(masks) == 1
            path, lanes = lookahead.layer(j, 0, 0, next(iter(masks)))
            choices = [([0] if adj(p, q) else [])+([1] if lane else [])
                       for p, q, lane in zip(path, path[1:], lanes)]
            expected[j] = set(product(*choices))
        actual = {tuple(map(int, '1'.join('0'*(a-1) for a in runs[::-1])))
                  for runs in alg.menu()[j]}
        assert actual == expected[j] and len(actual) == len(alg.menu()[j])
        for bits in expected[j]:
            for phase in (0, 1):
                path, lanes = lookahead.layer(j, phase, 0, bits)
                assert len(path) == k
                active = [lane if bit else None for bit, lane in zip(bits, lanes)]
                assert check(path, active, 0) == sum(bits)
    assert sum(map(len, expected.values())) == 22
    for p in (0, 1):
        for i in alg.SHORT:
            for j in alg.SHORT:
                assert lookahead.credit(p, j)[i] == credit[p][j][i] % 256
    print('22 masks on five shapes, both phases checked', flush=True)
    return expected


def exhaustive(word, masks, credit):
    """Try every retained subset and all segmentations of its gap flags."""
    h = [i for i, c in enumerate(word) if c == 'H']
    best = -1
    for n in range(24, len(h)+1):
        for kept in combinations(h, n):
            bits = tuple(int(b-a > 1) for a, b in zip(kept, kept[1:]))
            dp = [{} for _ in range(n+1)]
            dp[0][0, 0] = 0
            for t in range(n):
                for j, accepts in masks.items():
                    k = 1+len(next(iter(accepts)))
                    if t+k > n or bits[t:t+k-1] not in accepts:
                        continue
                    for (count, i), value in dp[t].items():
                        b = credit[count % 2][j][i]
                        if b >= 0:
                            key = count+1, j
                            dp[t+k][key] = max(dp[t+k].get(key, -1), value+b)
            for (count, i), value in dp[n].items():
                if count >= 8:
                    best = max(best, value+sum(bits))
    return best


def independent(word, masks, credit):
    """Forward row construction, keeping all possible final positions."""
    h = [i for i, c in enumerate(word) if c == 'H']
    # A bitset records reachable final H ranks, without greedy placement.
    n = len(h)
    limit = (1 << n)-1
    consecutive = sum(1 << t for t in range(1, n) if h[t]-h[t-1] == 1)
    def ends(start, bits):
        subset = 1 << start
        for bit in bits:
            if not subset:
                break
            if bit:
                first = (subset & -subset).bit_length()
                first += (consecutive >> first) & 1
                subset = limit & (-1 << first)
            else:
                subset = (subset << 1) & consecutive
        while subset:
            low = subset & -subset
            yield low.bit_length()-1
            subset -= low

    paths = [{} for _ in h]
    for t in range(n):
        entering = {(0, 0): 0}
        for z in range(t):
            for key, val in paths[z].items():
                entering[key] = max(entering.get(key, 0), val+(h[t] > h[z]+1))
        for j, inputs in masks.items():
            for bits in inputs:
                for end in ends(t, bits):
                    for (c, i), val in entering.items():
                        gain = credit[c % 2][j][i]
                        if gain >= 0:
                            key = c+1, j
                            paths[end][key] = max(paths[end].get(key, 0), val+gain+sum(bits))
    return max((a for state in paths for (c, i), a in state.items() if c >= 8), default=-1)


def validate(word, result, masks, credit):
    value, types, kept = result
    assert len(types) >= 8 and all(word[i] == 'H' for i in kept)
    assert sorted(set(kept)) == kept
    flags = tuple(int(b-a > 1) for a, b in zip(kept, kept[1:]))
    total, consumed, prev = sum(flags), 0, 0
    for p, j in enumerate(types):
        k = 1+len(next(iter(masks[j])))
        assert flags[consumed:consumed+k-1] in masks[j]
        b = credit[p % 2][j][prev]
        assert b >= 0
        total += b
        consumed += k
        prev = j
    assert consumed == len(kept) and total == value
    path = alg.realize(word, result)
    selected = set(kept)
    reduced = ''.join('H' if i in selected else 'P' for i in range(len(word)))
    low = audit(reduced, path)
    all_h = audit(word, path)
    assert all_h >= low >= value-111
    return all_h


def chain(gs):
    return 'PPP'+'H'+''.join('P'*m+'H' for m in gs)+'PP'


def optimization(masks, credit):
    rng = Random(8945)
    assert alg.plan('HH'*11+'H') is None
    sizes = set()
    for i, n in enumerate((24, 25, 26, 27, 27, 27, 28)):
        gs = [rng.choice([0, 0, 1, 2, 5]) for _ in range(n-1)] if i % 2 else [0]*(n-1)
        word = chain(gs)
        result = alg.plan(word)
        assert result[0] == exhaustive(word, masks, credit)
        validate(word, result, masks, credit)
        sizes.add(len(result[1]) % 4)
    for i in range(32):
        gs = rng.choices([0]*(i % 7+1)+[1, 2, 9], k=33+i % 18)
        if i % 4 == 0:
            gs = [0]*14+[1, 0, 1, 0, 1, 2, 9, 3, 1, 3, 0, 0, 1, 1, 1]+[0]*14
        word = chain(gs)
        result = alg.plan(word)
        assert result[0] == independent(word, masks, credit)
        validate(word, result, masks, credit)
        sizes.add(len(result[1]) % 4)
    assert sizes == set(range(4))
    print('7 exhaustive subset comparisons, 32 forward checks, all four endings', flush=True)


def obstruction(pattern, rows, credit):
    """All possible predecessor states. Arc cost is five times excess less 7k."""
    n = len(pattern)
    choices, inputs = [[] for _ in pattern], [[] for _ in pattern]
    for t in range(n):
        for j, (k, words) in enumerate(rows):
            if (pattern+pattern)[t:t+k-1] in words:
                choices[t].append((j, k))
                inputs[(t+k) % n].append(j)
    vertices = [(t, p, i) for t in range(n) for p in (0, 1) for i in inputs[t]]
    index = {s: i for i, s in enumerate(vertices)}
    arcs = [[(index[(t+k) % n, 1-p, j], 5*(3*b-8*k)-7*k)
             for j, k in choices[t] if (b := credit[p][j][i]) >= 0] for t, p, i in vertices]
    v = [0]*len(arcs)
    for _ in range(17):
        v = [max([0]+[cost+v[j] for j, cost in out]) for out in arcs]
    assert all(v[i] >= v[j]+cost for i, out in enumerate(arcs) for j, cost in out)
    data = len(arcs), sum(map(len, arcs)), max(v), v[index[0, 0, 0]]
    assert data == ((6466, 408867, 258, 43) if pattern == PATTERN else (6466, 409990, 256, 0))
    print('Cyclic upper certificate', data, flush=True)


def repeated(rows, credit):
    def read(pattern, sequence, t, p, i):
        value = 0
        for j in sequence:
            k, masks = rows[j]
            assert tuple(pattern[(t+u) % len(pattern)] for u in range(k-1)) in masks
            b = credit[p][j][i]
            assert b >= 0
            value += 3*b-8*k
            t, p, i = t+k, 1-p, j
        return t, p, i, value
    assert read(PATTERN, [72, 81, 72, 0, 0, 0], 0, 0, 0) == (42, 0, 0, 54)
    cycle = [63, 64, 65, 66, 0, 0, 0, 3, 72, 81, 26, 0, 0, 0]
    assert read(PATTERN, cycle, 42, 0, 0) == (132, 0, 0, 126)
    template = (0,)*29+(1,)*15
    assert read(template, [56, 64, 704], 0, 0, 0) == (37, 1, 704, 1)
    assert read(template, [703, 704], 37, 1, 704) == (81, 1, 704, 158)
    assert read(template, [0, 0], 37, 1, 704) == (43, 1, 0, 0)
    print('Both repeating row witnesses checked', flush=True)


def relaxation():
    """Rational witness in the pointwise relaxation of the uniform proof."""
    y = list(map(F, ('1 1/5 16/45 2/45 1/45 1/9 16/225 16/405 16/2025 2/405 '
                     '56864/20466675 0 0 107/162000 4/2025 52/15 52/15 88/5615').split()))
    spec = (None, 75000, ((710, 274, 82), (736, 350, 109), (704, 243, 192), (712, 272, 112)))
    box = [(a, a) for a in y[1:6]]
    assert tighten(box) == box
    assert all(l <= a <= u for a, (l, u) in zip(y[6:], fr.LIMITS, strict=True))
    table, _ = fr.program(box, contour=True)
    e, x, m, r, v, *_, q, _ = fr.BASIS
    table.append(2*r-v)
    for a, b, c in spec[2]:
        table.append(q-(a*e-(b-200)*(m-v)-c*r)/200)
    assert len(table) == 526
    for j, row in enumerate(table):
        slack = sum(a*b for a, b in zip(row, y, strict=True))
        assert slack >= 0, j
        rem = forced_replay.evaluate(y[1:], box, [(j, 10**10)], contour=True, strips=spec)
        assert rem == -F(1, 120)-slack, (j, rem, slack)
    assert y[16] == F(52, 15) == y[15]
    assert y[16] / F(139, 30) == F(104, 139)
    print('526 constraints checked twice, deficit 1/120 per H', flush=True)


def family(masks, credit):
    rng = Random(4429)
    for n in (6, 8, 20, 80):
        gs = TYPED*n
        assert tuple(map(bool, gs)) == PATTERN*n
        misses = scan(gs+(0,), False)
        assert len(misses) == 9*n and sum(i-1 in misses for i in misses) == 5*n
        word = chain(gs)
        result = alg.plan(word)
        assert result[0] >= 185*n-57
        actual = validate(word, result, masks, credit)
        target = (3*((834*n+12)//4)+3)//4
        assert actual >= target and alg.sufficient(word)
        print('Repeats', n, 'objective', result[0], 'contacts', actual,
              'required', target, flush=True)

    starts = {0: (7, 8, 10, 12, 16, 23, 47),
              5: (6, 7, 8, 10, 13, 17, 27, 62),
              10: (6, 7, 8, 9, 11, 14, 19, 31, 94),
              15: (5, 6, 7, 8, 9, 11, 15, 21, 37, 195)}
    for longs, limits in starts.items():
        for extra, n in enumerate(limits):
            slope = 419-60*extra+9*longs
            assert (n-1)*slope < 2724 <= n*slope
        assert 419-60*len(limits)+9*longs <= 0
    for extra, longs in ((0, 0), (1, 0), (6, 0), (4, 5), (3, 10), (9, 15)):
        n = starts[longs][extra]
        waste = [0]*n
        for _ in range(n*extra):
            waste[rng.randrange(n)] += 1
        gs = []
        for w in waste:
            group = [rng.choice([2, 3, 10, 51]) for _ in range(longs)]+[1]*(15-longs)+[0]*w
            rng.shuffle(group)
            gs.extend([0]*29+group)
        word = chain(gs)
        result = alg.plan(word)
        assert result[0] >= 185*n-57
        h, g, r, l = alg.stats(word)
        assert (h, g, l) == ((44+extra)*n+1, 15*n, longs*n) and r >= n
        s = validate(word, result, masks, credit)
        upper = (20*h-8-2*g-3*(r+l))//4
        assert 4*(result[0]-111) >= 3*upper
        assert alg.sufficient(word[::-1])
        if n <= 10:
            assert 4*audit(word[::-1], alg.direct(word[::-1])) >= 3*upper
        print('Mixed', n, extra, longs, 'H count', h, 'contacts', s, flush=True)
    for word in ('', 'H', 'PPHHHPP', 'HPPH'*13):
        assert audit(word, alg.fast(word)) == audit(word, alg.solve(word))


if __name__ == '__main__':
    relaxation()
    rows, credit = periodic_checks.read()
    masks = geometry(rows, credit)
    for order in (PATTERN, PATTERN[::-1]):
        obstruction(order, rows, credit)
    repeated(rows, credit)
    optimization(masks, credit)
    family(masks, credit)
