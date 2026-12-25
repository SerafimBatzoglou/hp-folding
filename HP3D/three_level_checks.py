"""Independent cubic geometry and score checks for THREE_LEVELS."""
from functools import cache
from itertools import product
import json
from pathlib import Path
from random import Random

import ports
import three_levels as alg
from walk_checks import audit

if not __debug__:
    raise RuntimeError("Checks require assertions")


def cubic(q):
    x, y, z = q
    return x+y, y+z, z+x


def edge(a, b):
    return sum((x-y)**2 for x, y in zip(cubic(a), cubic(b))) == 2


@cache
def region(start, end, kind, lane):
    """Exact union through depth 80, including all columns reaching infinity."""
    if kind == 0:
        assert lane is None and edge(start, end)
        return frozenset()
    assert start[2] == end[2] and lane
    one, a, b, d = lane
    sign = 1 if start[1] >= 1 else -1
    base = int(sign == 1)
    def depth(y):
        return sign*(y-base)
    area = set()
    if kind == 1:
        assert edge(start, one) and edge(one, end)
        area.add(one)
    else:
        assert kind == 2
        if d[0]:
            l, r, u, v, axis = ports.bend(a, b, d)
        else:
            l, r, u, v, axis = [], [], a, b, d
        assert axis == (0, sign, 0) and u[0] != v[0]
        # All finite routes before the bend plus the two shortest bent ones.
        for n in range(2, len(l)+len(r)+4):
            route = ports.detour(n, lane)
            assert len(route) == len(set(route)) == n
            assert all(edge(x, y) for x, y in zip([start]+route, route+[end]))
            area.update(route)
        assert all(depth(y) < 80 for x, y, z in area)
        for x, y, z in (u, v):
            column = {(x, base+sign*j, z) for j in range(depth(y), 81)}
            assert column.isdisjoint(l+r)
            area.update(column)
        assert edge(u, v)
        assert edge((u[0], u[1]+sign, u[2]), v) or edge(u, (v[0], v[1]+sign, v[2]))
    assert all(-63 <= x <= 63 and 1 <= depth(y) <= 80 and z == start[2]
               for x, y, z in area)
    return frozenset(area)


def lanes(raw):
    return [None if not s else tuple(map(tuple, s)) for s in raw]


def invert(p):
    return 2-p[0], 1-p[1], 2-p[2]


@cache
def check_end(points, side, mask, long):
    for flip in (False, True):
        line = [invert(q) if flip else q for q in points]
        occupied = set(line)
        assert len(side) == 6
        for t, spec in enumerate(side):
            kind = ((mask >> t) & 1)+((long >> t) & 1)
            if flip and spec:
                spec = tuple(invert(p) for p in spec[:3])+(tuple(-i for i in spec[3]),)
            area = region(line[t], line[t+1], kind, spec)
            assert occupied.isdisjoint(area)
            occupied.update(area)
            if spec:
                one, x, y, d = spec
                assert region(line[t+1], line[t], kind, (one, y, x, d)) == area


def table():
    data = json.loads(Path(__file__).with_name('three_level_paths.json').read_text())
    assert len(data) == 2
    for n, (raw, front, back, orders) in enumerate(data, 24):
        h = set(map(tuple, raw))
        assert len(h) == len(raw) == n
        base = set(product(range(3), (0,), range(3)))
        facing = set(product(range(3), (1,), range(-1, 4)))
        facing.update(product(range(3), (0,), (-1, 3)))
        assert base <= h and all(0 <= z <= 2 and y <= 0 for x, y, z in h)
        assert {p for p in h if p[1] == 0} == base | {(3, 0, z) for z in range(27-n)}
        def edges(s):
            return (sum(edge(a, b) for a in s for b in s)//2
                    + sum(edge(a, b) for a in s for b in facing))
        assert edges(base) == 50 and edges(h) == (116 if n == 24 else 120)
        for side in (front, back):
            labels = {(i, k) for i, k, _, _ in side}
            assert len(side) == len(labels)
            assert labels == {(i, k) for i, _ in labels for k in range(64)
                              if 0 <= i < 64 and not k & ~i}
        checked = set()
        for (i, k, u, a), (j, m, v, b) in product(front, back):
            order = orders[u][v]
            assert sorted(order) == list(range(n))
            points = [tuple(raw[t]) for t in order]
            assert points[0] == (0, 0, 0) and points[-1] == (27-n, 0, 2)
            if (u, v) not in checked:
                assert all(edge(x, y) for x, y in zip(points[6:-7], points[7:-6]))
                checked.add((u, v))
            assert all(p[2] == 0 for p in points[:7]) and all(p[2] == 2 for p in points[-7:])
            check_end(tuple(points), tuple(lanes(a)), i, k)
            check_end(tuple(points[::-1]), tuple(lanes(b)), j, m)
            def kinds(x, y):
                return [((x >> t) & 1)+((y >> t) & 1) for t in range(6)]
            gaps = kinds(i, k)+[0]*(n-13)+kinds(j, m)[::-1]
            actual, routes = alg.cluster(gaps)
            assert actual == points and routes[:6] == lanes(a) and not any(routes[6:-6])
            assert routes[-6:] == [None if not s else (s[0], s[2], s[1], s[3])
                                   for s in lanes(b)[::-1]]
        counts = (len({i for i, *_ in front})*len({j for j, *_ in back}),
                  len(front)*len(back), len(checked))
        assert counts == ((616, 12375, 154) if n == 24 else (783, 15093, 150))
        print('Sites, adjacent pairs, interiors, typed cases, orders', n, edges(h), *counts, flush=True)


def jumps(bits, t):
    for n, menu in enumerate(alg.masks(), 24):
        key = sum(bits[(t+j) % len(bits)] << j for j in range(n-1))
        if key in menu:
            first, marked, c = menu[key]
            yield first, marked[-1], t+n, c


def cycles():
    import endpoint_checks
    from widening_barrier import prove
    for w, target in zip(alg.PERIODS, (132, 138), strict=True):
        print('Length', len(w), flush=True)
        for s in sorted({w, w[::-1]} if w[::-1] not in w+w else {w}):
            prove(s, target-1, supplement=endpoint_checks.supplement)
            if s == w:
                first, _, last = alg.SHAPES[len(s)-39]
                rows = [(first, len(s)-15, last)]+[(0, 3)]*5
                prove(s, target, supplement=endpoint_checks.supplement,
                      triples=jumps, witness=(37, rows))


def counts():
    from collections import Counter
    from fractions import Fraction
    import edit_strip
    import lookahead
    import mixed_tiles
    import widening_barrier
    assert alg.PERIODS[0] == widening_barrier.WORD
    for q, (w, menu) in enumerate(zip(alg.PERIODS, alg.masks(), strict=True)):
        n = q+24
        geom = 115+3*q
        raw, left, right, _ = json.loads(Path(__file__).with_name(
            'three_level_paths.json').read_text())[q]
        h = set(map(tuple, raw))
        first, mid, last = alg.SHAPES[q]
        for p, j in enumerate((first, mid, last)):
            sites = {v[:2] for v in h if v[2] == p}
            k, width, _, extra = lookahead.catalogue()[j]
            assert len(sites) == k and sum(y == 0 for x, y in sites) == width
            assert sites == {(0, 0), (1, 0), (2, 0)} | {v[:2] for v in extra[p % 2]}
        for i, (_, _, _, (_, prev)) in enumerate(lookahead.catalogue()):
            extra = sum(edge((x, y, -1), v) for x, y, _ in prev for v in h if not v[2])
            # Crossings to the new base are already in the preceding row's credit.
            extra -= sum(edge((x, y, -1), (a, 0, 0)) for x, y, _ in prev for a in range(3))
            assert lookahead.credit(0, first)[i]+menu[0][-1] == geom-40+extra
        assert all(z == 8 for p in (0, 1) for z in lookahead.credit(p, 0))
        assert all((i, rows, y-mask.bit_count()) ==
                   (first, (-1-q, mid, last), lookahead.credit(1, mid)[first]+lookahead.credit(0, last)[mid])
                   for mask, (i, rows, y) in menu.items())

        # Extend interiors one bit at a time. Start with a preceding one.
        state = Counter()
        for key in menu:
            r = sum((key >> i & 1) == 0 and (i == 0 or key >> (i-1) & 1)
                    for i in range(n-1))
            state[key >> (n-2), key.bit_count(), r] += 1
        for _ in range(15):
            out = Counter()
            for (z, g, r), count in state.items():
                out[0, g, r+z] += count
                out[1, g+1, r] += count
            state = out
        count = sum(c for (_, g, r), c in state.items()
                    if not mixed_tiles.shortfall(len(w), g+1, r, geom+g+1))

        # Reassemble from the two mask lists and independently enumerate all tails.
        a = {format(i, '06b')[::-1] for i, *_ in left}
        b = {format(j, '06b') for j, *_ in right}
        interiors = [u+'0'*(n-13)+v for u in a for v in b]
        assert {int(s[::-1], 2) for s in interiors} == set(menu)
        tails = Counter((s[0], s.count('1'), s.count('01')) for s in
                        (format(i, '015b')+'1' for i in range(32768)))
        second = 0
        for s in interiors:
            for (bit, x, y), c in tails.items():
                g = x+s.count('1')
                r = y+(s+bit).count('01')
                v = geom+g
                if 375*v+353*g+364*r >= 1466*len(w) and 993*v+255*g+624*r >= 3550*len(w):
                    second += c
        assert second == count == (1651154, 841805)[q]
        s = w[37:]+w[:37]
        assert s[:n-1] in interiors and s[-1] == '1'
        g, r = s.count('1'), (s+s[0]).count('01')
        t = sum((s+s).startswith('111', j) for j in range(len(w)))
        v = geom+g
        assert v == (132, 138)[q] and not mixed_tiles.shortfall(len(w), g, r, v)
        slack = min(Fraction(k*v+a*len(w)+b*g+c*r+d*t, k) for k, a, b, c, d in edit_strip.ROWS)
        assert slack == (1, Fraction(5, 7))[q]
        print('Dictionary, score, g,r,t and minimum edit slack', count, v, g, r, t, slack, flush=True)


def physical():
    import scales
    import lookahead
    from fold import score
    rng = Random(169)
    # Arbitrary typed interiors. Exercise all four paddings, adjacent
    # clusters separated by one row, and both terminal widths of that row.
    caps = set()
    for case in range(16):
        rows, gaps = [], []
        payment = 0
        prev = 0
        for r in range(4):
            q = (r+case//4) % 2
            n = q+24
            key = rng.choice(list(alg.masks()[q]))
            first, marked, val = alg.masks()[q][key]
            payment += lookahead.credit(0, first)[prev]+val
            rows.extend(marked)
            gaps.extend((key >> i & 1)*rng.choice([1, 2, 3, 63, 131, 175]) for i in range(n-1))
            prev = marked[-1]
            if r == 3 and case % 4 == 0:
                continue
            z = 46 if case//8 else 0
            bridge = rng.choice([137, 1, 2]) if z == 46 or r % 2 else 0
            payment += bool(bridge)+lookahead.credit(1, z, bool(bridge))[prev]
            prev = z
            rows.append(z)
            gaps += [bridge]+[0]*(lookahead.catalogue()[z][0]-1)
            if r != 3:
                gaps.append(151)
                payment += 1
        rows.extend([0]*((case-1) % 4 if case % 4 else 0))
        pads = (3-len(rows)) % 4
        while sum(lookahead.catalogue()[j if j >= 0 else alg.SHAPES[-1-j][0]][0]
                  for j in rows) > len(gaps)+1:
            gaps += [0, 0, 0]
            payment += 8
        positions = [0]
        for g in gaps:
            positions.append(positions[-1]+g+1)
        _, keep, reps = alg.prepare(positions, rows)
        caps.add((pads, len(reps) == 3))
        word = 'H'+''.join('P'*g+'H' for g in gaps)
        path = alg.path(positions, rows)
        assert audit(word, path) == score(word, path) >= payment-alg.LOSS
        assert len(keep) <= len(positions)
    assert len({a for a, _ in caps}) == 4 and {b for _, b in caps} == {True, False}
    print('Padding and cap tests', sorted(caps), flush=True)

    for case in range(5):
        words = [s[37:]+s[:37] for s in alg.PERIODS]
        choices = [case if case < 2 else rng.randrange(2) for _ in range(8+case % 2)]
        flags = ''.join(words[i] for i in choices)[:-1]
        floor = sum((132, 138)[i] for i in choices)-1
        if case == 4:
            flags = flags[:62]+'01010110000100001111'+flags[62:]
            floor = 0
        gaps = [int(b)*(case+1 if case < 2 else rng.choice([1, 2, 17, 99, 211]))
                for b in flags]
        word = 'H'*101+''.join('P'*g+'H' for g in gaps)+'H'*100
        positions = [i for i, x in enumerate(word) if x == 'H'][100:-100]
        v, rows, keep = alg.plan(positions)
        assert v >= floor and any(i < 0 for i in rows)
        assert v == alg.rate(list(map(int, flags)))
        path = alg.guarded_strip(word)
        actual = audit(word, path)
        assert actual == score(word, path) >= v-alg.LOSS
        print('Guarded', len(positions), len(keep), rows.count(-1), rows.count(-2),
              v, actual, flush=True)
    word = 'H'*101+''.join('PPH' if b == '1' else 'H' for b in
                           (alg.PERIODS[0]+alg.PERIODS[1])*15)+'H'*100
    ids = [i for i, x in enumerate(word) if x == 'H']
    path = scales.join(word, ids, 512, alg.guarded_strip)
    assert audit(word, path) == score(word, path)
    print('Joined', len(ids), score(word, path), flush=True)


if __name__ == '__main__':
    import sys
    if sys.argv[1:] == ['--cycles']:
        cycles()
    else:
        assert len(sys.argv) == 1
        table()
        counts()
        physical()
