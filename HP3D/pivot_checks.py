"""Independent geometry, optimizer, averaging and ratio checks for PIVOT.md."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

from charged import parameters
from patterns import adj, crossing, edges, fcc
from pivot import plan, turn, stations, means, counts, shared, pivot, solve, build as build_strip
from policy import ROOT
from relay import values
from special import site
from special_checks import brute
from switches import shapes, switches, switched
from terrace_checks import check
from two_ends import expand
from walk_checks import audit, DELTAS
from zigzag_checks import upper

if not __debug__:
    raise RuntimeError('Use assertions')


def contacts(a, b):
    return sum(adj(x, y) for x in a for y in b)


def geometry():
    lib = shapes()
    bar = tuple(product(range(3), range(2), (0,)))
    P = [tuple(sorted((x, -a, 0) for x, a in h if (x, -a, 0) not in bar)) for _, h, d in lib]
    Q = [
        tuple(sorted((w - 1 - x + a, -a, 0) for x, a in h if (w - 1 - x + a, -a, 0) not in bar))
        for w, h, d in lib
    ]
    R = [tuple((2 - x, 1 - y, z) for x, y, z in a) for a in P]
    assert max(crossing(bar, q) for q in P) == 3
    assert max(crossing(q, bar) for q in P) == 1
    caploss = []
    total = 0
    for t in range(3, 15):
        for x in (2, 3):
            left = (x, 0, 0)
            right = (2, 1, 0)
            c, lanes = turn(left, right, t, 1)
            assert len(c) == t and min(z for _, _, z in c) == 1
            assert c[0] == (2, 0, 1) and c[-1] == (2, 1, 1)
            assert check([left] + c + [right], lanes) == t + 1
            assert lanes[0][1:] == ((x + 1, 0, 0), (3, 0, 1), (1, 0, 0))
            assert lanes[-1][1:] == ((3, 1, 1), (3, 1, 0), (1, 0, 0))
            assert all(a[2] >= 1 and b[2] >= 1 and u[2] >= 0 for _, a, b, u in lanes[1:-1])
        top = edges(tuple(c)) + contacts(c, bar)
        leftloss = [crossing(u, bar) - contacts(u, c) for u in P]
        rightloss = [crossing(bar, u) - contacts(v, c) for u, v in zip(P, R)]
        worst = -1
        for j, (w, h, _) in enumerate(lib):
            if len(h) != t:
                continue
            q = Q[j]
            lead = 11 + edges(bar + q) - 9 + crossing(bar, q) + crossing(q, bar)
            nxt = max(crossing(q, u) + d for u, d in zip(P, rightloss))
            for i, (u, d) in enumerate(zip(P, leftloss)):
                if lib[i][0] < w:
                    continue
                credit = lead + crossing(u, q)
                assert credit == t + values(1, True)[j][i]
                worst = max(worst, credit + d + nxt - top)
                total += len(P)
        caploss.append(worst)
    assert caploss == [4, 7, 11, 14, 22, 25, 27, 30, 32, 36, 42, 44]
    dummy = []
    for d in range(12):
        lost = [(x if z % 2 == 0 else 2 - x, 1, z) for i in range(d) for z, x in [divmod(i, 3)]]
        others = set(product(range(3), range(2), range(5))) - set(lost)
        others.update((3, 0, z) for z in range(5))
        z = (d + 2) // 3
        extra = max(contacts(lost, [(2 - x, 1 - y, z) for x, y, _ in v]) for v in (Q if z % 2 else P))
        dummy.append(contacts(lost, others) + edges(tuple(lost)) + extra)
    assert dummy == [0, 6, 12, 17, 22, 28, 33, 38, 44, 49, 54, 60]
    worst = max(F(cost) - F(11 * d, 3) for d, cost in enumerate(dummy))
    assert F(9702, 600) + max(caploss) + 13 + 4 + worst - 1 < 96
    print(total, 'top triples, cap losses', caploss, 'deletion costs', dummy, flush=True)


def shell():
    # Use squared distance two in the cubic embedding for all incidences.
    for w in range(2, 86):
        p = 4 * w
        table = {fcc(site(t, w)): t for t in range(-p, 2 * p)}
        pairs = Counter()
        degrees = 0
        for i in range(p):
            x, y, z = fcc(site(i, w))
            js = [table[x + a, y + b, z + c] for a, b, c in DELTAS if (x + a, y + b, z + c) in table]
            for j in js:
                if j > i:
                    pairs[j - i] += 1
            degrees += len(js)
        assert degrees == 4 * (9 * w - 5)
        assert sum(k * v for k, v in pairs.items()) == 2 * (12 * w * w - 3 * w - 2)
        assert pairs == {
            j: 2 * (1 + (j < 2 * w) + (w - 1) * (j == 2 * w) + (2 * w - 2) * (j == 1))
            for j in range(1, p)
        }
    rng = Random(46221)
    checks = 0
    for i in range(64):
        mask = bytearray(rng.randrange(3) != 0 for _ in range(32 + 2 * i))
        for av, w in means(mask):
            inc = 0
            for v, t in counts(mask, w):
                points = [fcc(site(t + j, w)) for j, y in enumerate(mask) if y]
                real = set(points)
                degree = sum((x + a, y + b, z + c) in real for x, y, z in points for a, b, c in DELTAS)
                assert degree == 2 * v
                checks += 1
                inc += v
            assert inc >= av * 4 * w
    print(84, 'widths,', checks, 'offsets', flush=True)


def forward(gs):
    # Enumerate paths ending at exactly each real prefix.
    h = len(gs) + 1
    tab = [{} for t in range(h + 1)]
    tab[0][0, 0] = 0
    best = 0
    for pos, row in enumerate(tab):
        if not row:
            continue
        best = max(best, 3 * max(row.values()) - 8 * pos)
        for j, (_, shape, words) in enumerate(shapes()):
            k = len(shape)
            if pos + k > h:
                continue
            x = sum(1 << t for t, g in enumerate(gs[pos : pos + k - 1]) if g)
            if x not in words and x not in switches().get(j, ()):
                continue
            nxt = tab[pos + k]
            for (p, i), v in row.items():
                b = values(p, True)[j][i]
                if b is not None:
                    nxt[1 - p, j] = max(nxt.get((1 - p, j), 0), v + b)
    return best


def physical():
    rng = Random(374221)
    stats = Counter()
    for n in range(8):
        for gs in product((0, 1, 3), repeat=n):
            rs, mask = stations(gs)
            assert mask.count(0) == gs.count(3) - brute(tuple(min(2, t) for t in gs))
            stats['station checks'] += 1
    for i in range(250):
        gs = rng.choices([0] * (i % 8) + [1, 2, 3, 9, 26], k=rng.randrange(15, 300))
        s = 'P' * (i % 7) + 'H' + ''.join('P' * t + 'H' for t in gs) + 'P' * (i % 11)
        h, g, r, l = parameters(s)
        rs, mask = stations(gs)
        avg, w = max(means(mask))
        v = audit(s, shared(s)) + h - 1 - g
        assert v == max(counts(mask, w))[0] >= avg
        if h >= 154:
            b, _, _, c = lines(h)[-1]
            assert v - gs.count(0) >= b + g - c * l
        stats['sheet walks'] += 1
        if i >= 52:
            continue
        rows, stop, d = plan(gs)
        assert sum(len(shapes()[j][1]) for j in rows) == h + d and 0 <= d <= 11
        assert len(rows) % 4 == 3 and all(j == 0 for j in rows[len(rows) - (h + d - stop) // 3 :])
        raw = 0
        for q, j in enumerate(rows):
            raw += values(q % 2, True)[j][rows[q - 1] if q else 0]
        if i < 12:
            assert 3 * raw - 8 * (h + d) == forward(gs)
            stats['forward'] += 1
        if h >= 99:
            v = audit(s, pivot(s))
            assert 200 * (3 * raw - 8 * d) >= 3 * (726 * h - 309 * g - 122 * r) - 9702
            assert 200 * v >= 726 * h - 109 * g - 122 * r - 19200
            stats['pivot walks'] += 1
            if h >= 141:
                old = audit(s, switched(s))
                stats['old walks'] += 1
                stats['gains'] += v > old
                stats['largest gain'] = max(stats['largest gain'], v - old)
    # Force every possible dummy count near the minimum allowed population.
    for d in range(12):
        h = 105 - d
        rows = [0] * 35
        if h < 99:
            h += 12
            rows += [0] * 4
        gs = ([0, 1, 2, 21, 20] * 24)[: h - 1]
        s = 'P' * 45 + 'H' + ''.join('P' * t + 'H' for t in gs) + 'P' * 57
        path, specs = build_strip(gs, rows)
        x, y, z = path[h - 1]
        walk = (
            [(0, 0, j) for j in range(-45, 0)]
            + expand(path[:h], specs[: h - 1], gs)
            + [(x, y, z - 1 - j) for j in range(57)]
        )
        assert len(path) == h + d
        audit(s, walk)
        stats['forced dummy counts'] += 1
    for s in ('', 'PPPH', 'HP' * 61, 'PPHHPPHPH' * 34):
        assert audit(s, solve(s)) >= 0
        stats['combined'] += 1
    print(dict(stats), flush=True)


rho = F(351, 500)


def lines(h):
    w = (isqrt((5 * h) // 3) + 1) // 2
    a, b = 9 * w // 50, 9 * w // 25
    u = F(2 * a * (a + 1) + b * (b + 1), 16 * w * w)
    z = F(a * (a + 1) + b * (b + 1), 4 * w)
    C = F(9, 2) - F(5 + a + b, 2 * w) + u
    S = F(7 * h + 5, 2) - F(5 * h - 2, 2 * w) - 6 * w - u * (h - 1) - z
    assert C > 0 and 2 <= w <= isqrt(h) and 4 * w <= h
    return [
        tuple(F(i, 200) for i in (A * h - K, B, D, L))
        for A, B, D, L, K in [
            (660, -4, 0, 0, 8616),
            (672, 0, 104, 0, 9390),
            (684, -24, 68, 0, 12012),
            (726, -109, 122, 0, 19200),
            (570, 200, 0, 110, 4350),
        ]
    ] + [(S, 1, 0, C)]


def attempt(h, U):
    q = lines(h)
    slopes = [(b + 2 * d - rho, b + 2 * c - rho) for y, b, d, c in q]
    best = F(-1 << 22), None
    for I in [(0, 1, 4), (0, 2, 4), (1, 2, 5), (2, 4, 5), (2, 3, 5)]:
        (a, b), (c, d), (e, f) = (slopes[i] for i in I)
        w = [c * f - d * e, e * b - f * a, a * d - b * c]
        den = sum(w)
        if not den or any(x * den < 0 for x in w):
            continue
        val, g, r, l = [sum(x * y for x, y in zip(row, w)) / den for row in zip(*(q[i] for i in I))]
        if g < -rho / 2 or g > rho:
            continue
        assert g + 2 * r == g + 2 * l == rho
        m = val - rho * (5 * h + 1) + (2 * g + rho) * (6 * h - U) / 3
        best = max(best, (m, I))
    return best


def arithmetic():
    for x in (F(21, 593), F(3557181, 100000000), F(3557182, 100000000)):
        p = 42 - 1144 * x - 1032 * x * x
        assert p == (1 + x) * (42 - 1186 * x) + 154 * x * x
        assert (p > 0) == (x <= F(3557181, 100000000))
    mix = (830, 55, 115)
    rows = ((3630, -545, -610, 0, 96000), (3420, -120, -340, 0, 60060), (3500, 1000, 0, -4500, 7000))
    assert sum(mix) == 1000
    num = [sum(i * j for i, j in zip(mix, col)) for col in zip(*rows)]
    assert num == [3603500, -343950, -525000, -517500, 83788300]
    assert all(F(x, 1000000) >= -rho * y / 4 for x, y in zip(num[1:4], (2, 3, 3)))
    assert (num[0] - 5000000 * rho) * 1400 >= num[-1] + 1000000 * rho + 1150000 * 38
    x = F(1, 24)
    rows = (
        (3630, -545, -610, 0),
        (3500 * (1 - x * x), 1000, 0, -4500 + 7000 * x - 3500 * x * x),
        (4250, -4250, -250, 0),
        (4000, 0, -3000, -6000),
    )
    mix = (206233750, 29273184, 604199, 861482)
    assert sum(mix) == 236972615
    for col, t in zip(zip(*rows), (20, -2, -3, -3)):
        assert sum(i * j for i, j in zip(mix, col)) == 250 * 171384111 * t
    rng = Random(71293)
    for n in range(16, 260):
        m = bytearray(rng.randrange(4) != 0 for _ in range(n))
        for i in range(1, n):
            if not m[i - 1]:
                m[i] = 1
        h = sum(m)
        d = n - h
        W = isqrt(h)
        D = [i for i, y in enumerate(m) if not y]
        A = Counter(j - i for i in D for j in D if i < j)
        N = lambda k: sum(v for i, v in A.items() if i < k)
        fall = lambda k: sum((k - i) * v for i, v in A.items() if i < k)
        for av, w in means(m):
            V = F(N(2 * w) + N(4 * w) + (w - 1) * A[2 * w], 2 * w)
            assert av == V + F((9 * w - 5) * (h - d) - 12 * w * w + 3 * w + 2, 2 * w)
            if h >= 154 and w == (isqrt((5 * h) // 3) + 1) // 2:
                y, _, _, c = lines(h)[-1]
                assert av - h + 1 >= y - c * d
        for k in (2, 4):
            t = 0
            left = right = 0
            for q in range(1, W):
                t += N(k * q)
                f = fall(k * q)
                assert k * t >= f and 2 * f >= F((k * q * d) ** 2, n + k * q - 1) - k * q * d
                left += F((W - q) * N(k * q), 2 * q)
                right += F(W * t, 2 * q * (q + 1))
            assert left == right
        assert 2 * sum((W - w) * A[2 * w] for w in range(1, W)) >= F((W * d) ** 2, n + 2 * W) - W * d
    print('finite and asymptotic mixtures, 244 mask tests', flush=True)


def comparison():
    from seventy_checks import build

    (ROOT / '.scratch').mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / '.scratch') as folder:
        data = []
        for src in ('stagger', 'stagger_forward'):
            data.append(run([build(folder, src)], capture_output=True, text=True, check=True).stdout)
        assert data[0] == data[1]
        tab = [tuple(map(int, line.split())) for line in data[0].splitlines()]
        assert len(tab) == 800 and all(
            n == i and u == 3 * w // 16 for i, (n, f, w, u) in enumerate(tab, 1)
        )
        bounds = [0] + [u for n, f, w, u in tab] + upper()[801:]
        margins = []
        tests = range(154, 1400)
        for h in tests:
            m, I = attempt(h, bounds[h])
            assert m >= 0
            margins.append((m, h, I))
        print('minimum', min(margins), 'triples', dict(Counter(I for m, h, I in margins)), flush=True)
        run(
            [build(folder, 'pivot_bound')],
            input=''.join(f'{h} {bounds[h]}\n' for h in tests),
            text=True,
            check=True,
        )


if __name__ == '__main__':
    geometry()
    shell()
    arithmetic()
    comparison()
    physical()
