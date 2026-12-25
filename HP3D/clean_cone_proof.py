"""Cycle identities and coefficient certificate for CLEAN_CONE. No LP solver needed."""
from collections import Counter, defaultdict
from fractions import Fraction as Rat
from itertools import combinations_with_replacement as multisets, product
from math import lcm
from pathlib import Path

import clean_cone
import fourth_run_profile
import sheet_basis
import window_sheet as sheet

if not __debug__:
    raise RuntimeError("Enable assertions")

RAYS = ('0', '2', '01', '01221', '012221', '0122221', '01222221', '012222221')
H = lcm(*map(len, RAYS))
CERT = Path(__file__).with_name('clean_cone_weights.txt')
EPS = Rat(1, 100000)
DROP = {95, 381, 607, 699, 612, 613, 704, 705}
LOWER = {122, 408, 601, 693}


def projected(z):
    a = list(z)
    for i in DROP:
        a[i] = 0
    for i in (122, 408):
        a[i] -= z[23]
    a[23] = 0
    for i in (601, 693):
        a[i] = z[3]-z[7]-(z[2]-z[1]-z[3])
    return a


def weights(z):
    h, x, g, r, _, _, _, y, f = z[:9]
    b = g-r-x
    p = z[34], z[36], z[44], z[202]
    q = b-sum(p)
    free = x-6*q-sum(i*v for i, v in enumerate(p, 2))
    return (h-g-r, free, r-b, *p, q, r-y, f, z[301])


def sums(rows):
    return tuple(map(sum, zip(*rows, strict=True)))


def gap_graph(allowed=clean_cone.ALLOWED):
    rows = {}
    for a, b, row in fourth_run_profile.graph(True)[0]:
        path = a+(b[-1],)
        if not any(i or j for _, i, j in path):
            rows[''.join(str(d) for d, _, _ in path)] = row
    return {s: rows[s] for s in map(''.join, product('012', repeat=7))
            if all(s[j:j+3] in allowed for j in range(5))}


def differences(graph):
    tree = {'000000': (0,)*sheet.SIZE}
    queue = list(tree)
    for a in queue:
        for c in '012':
            s = a+c
            if s not in graph:
                continue
            b = s[1:]
            z = sums((tree[a], graph[s]))
            if b not in tree:
                tree[b] = z
                queue.append(b)
            else:
                yield tuple(i-j for i, j in zip(z, tree[b], strict=True))
    assert set(tree) == {s[:-1] for s in graph} == {s[1:] for s in graph}


def nonnegative(graph, func):
    # Inequalities verified by telescoping along arcs.
    d = {s[:6]: 0 for s in graph}
    for _ in range(len(d)):
        for s, z in graph.items():
            d[s[1:]] = min(d[s[1:]], d[s[:-1]]+func(z))
    assert all(d[s[:-1]]+func(z) >= d[s[1:]] for s, z in graph.items())


def basis(allowed=clean_cone.ALLOWED, periods=RAYS, project=projected, intensities=weights,
          drop=DROP, four_zeros=False):
    graph = gap_graph(allowed)
    n = len(periods)
    assert all(H % len(w) == 0 for w in periods)
    diff = list(differences(graph))
    for i in (*range(n+1), n+2):
        nonnegative(graph, lambda z: intensities(z)[i])
    for j in LOWER:
        nonnegative(graph, lambda z: z[j]-project(z)[j])
        nonnegative(graph, lambda z: z[j])
    checks = (lambda z: z[7], lambda z: z[3]-z[7]-z[301],
              lambda z: z[0]-z[2]-2*z[3]+z[7]-z[301])
    for test in checks:
        nonnegative(graph, test)

    cols = set(range(9)) | {23, 300, 301}
    for c, js in sheet.terms():
        if drop.intersection(js):
            assert c > 0 and any(all(project(z)[j] == 0 for z in diff) for j in js)
            continue
        if LOWER.intersection(js):
            assert c > 0 and sum(i in LOWER for i in js) == 1
        if all(any(project(z)[j] for z in diff) for j in js):
            cols.update(js)
    rows = []
    for i, w in enumerate(periods):
        z = sums(graph[(w*8)[j:j+7]] for j in range(len(w)))
        assert intensities(z) == tuple(int(i == j) for j in range(n+3))
        rows.append([x*(H//len(w)) for x in project(z)])
    extra = {89: -1, 375: -1} if four_zeros else {}
    for changes in ({7: -1, 600: 1, 692: 1, 601: 1, 693: 1, **extra}, {8: 1},
                    {301: 1, 606: 1, 698: 1, **extra}):
        rows.append([H*changes.get(i, 0) for i in range(sheet.SIZE)])

    for z in diff:
        q, v = intensities(z), project(z)
        lengths = (*map(len, periods), 1, 1, 1)
        assert sum(m*a for m, a in zip(lengths[:n], q[:n], strict=True)) == z[0]
        for j in cols:
            assert H*v[j] == sum(row[j]*a*b for row, a, b in zip(
                rows, q, lengths, strict=True)), j
    for c, js in sheet.terms():
        if not cols.issuperset(js):
            assert any(all(row[j] == 0 for row in rows) for j in js)
    assert all(len(z) == sheet.SIZE for z in rows)
    print(len(graph), 'arcs', len(diff), 'differences', len(cols), 'columns')
    return rows


SCALE = lcm(8*H**5, 4*5876*H, 100000*H, 128*H)
UNIT = 10**10


def scaled(v):
    a = Rat(v, H)*SCALE
    assert a.denominator == 1
    return int(a)


def charges(z):
    h, _, g, r, _, _, _, y, f = z[:9]
    t, d = r-y, z[301]
    u = 3*sheet_basis.upper(z)/4+EPS*h
    prices = sheet_basis.offers(z[:24]+z[300:302])
    slack = [scaled(p-u) for p in prices]
    assert len(slack) == 31
    slack.extend(map(scaled, (-y, f-t, f-y, d-t, g+r+t+d-h)))
    return scaled(Rat(7*h, 2)+g-u), slack


def expand(rows, dense, aux=3):
    # Integer coefficients in SCALE units. Variables are mass fractions
    # of the periods followed by auxiliary rates with no mass.
    n = len(rows)-aux
    poly = defaultdict(int)
    table = list(zip(*rows, strict=True))
    if dense:
        for j in (601, 693):
            table[j] = (0,)*len(rows)
    terms = [(1, (sheet.SIZE,))]+list(sheet.terms())
    table.append(tuple(charges(row)[0] for row in rows))
    for c, ids in terms:
        if any(not any(table[i]) for i in ids):
            continue
        variable = [i for i in ids if any(table[i][n:])]
        if len(variable) > 1:
            # The two terms used in SINGLE_GROUPS are positive times
            # a fixed square times a varying square. Retain the tangent
            # at zero auxiliary rates, deleting a nonnegative remainder.
            assert aux > 3 and c > 0 and len(variable) == 2
            assert len(set(variable)) == 1 and len(ids) == 4
            assert sorted(Counter(ids).values()) == [2, 2]
        if ids == (sheet.SIZE,):
            part = {(): 1}
        else:
            part = {(): c*(SCALE//(8*H**len(ids)))}
        for j in (*ids, *(0 for _ in range(5-len(ids)))):
            step = defaultdict(int)
            col = [a//H for a in table[0]] if j == 0 else table[j]
            assert j or all(a % H == 0 for a in table[0])
            for i, a in enumerate(col):
                if a:
                    for key, v in part.items():
                        step[tuple(sorted((*key, i)))] += v*a
            part = step
        for key, v in part.items():
            if key[-2] < n:
                poly[key] += v
            else:
                assert len(variable) == 2
    return poly


def verify(rows, cert, size, aux=3, extra=None):
    n = len(rows)-aux
    assert all(row[0] == (H if i < n else 0) for i, row in enumerate(rows))
    prefix = tuple(multisets(range(n), 4))
    assert all(0 not in ids for _, ids in sheet.terms())
    base = [expand(rows, dense, aux) for dense in (False, True)]
    keys = set(multisets(range(n), 5)) | {p+(j,) for p in prefix for j in range(n, n+aux)}
    assert len(keys) == size
    end = count = cells = 0
    minimum = None
    used = set()
    for line in cert.read_text().splitlines():
        left, right, *terms = line.split()
        lo, hi = int(left), int(right)
        assert end == lo < hi <= 10000
        end = hi
        slack = []
        for k, row in enumerate(rows):
            first = scaled(Rat(lo*row[0], 10000)-row[2])
            last = scaled(row[2]-Rat(hi*row[0], 10000))
            more = [] if extra is None else [SCALE*v for v in extra(k)]
            slack.append(charges(row)[1]+more+[first, last])
        width = len(slack[0])
        assert all(len(c) == width for c in slack)
        poly = base[lo >= 3100]
        costs = {k: UNIT*poly[k] for k in keys}
        for term in terms:
            i, j, y = map(int, term.split(':'))
            assert 0 <= i < len(prefix) and 0 <= j < width and y > 0
            used.add(j)
            for k, row in enumerate(slack):
                costs[tuple(sorted((*prefix[i], k)))] += y*row[j]
        v = min(costs.values())
        assert v > 0, (lo, hi, v)
        minimum = min(v, minimum) if minimum is not None else v
        count += len(terms)
        cells += 1
    assert end == 10000
    print(cells, 'intervals', count, 'weights', len(keys)*cells, 'coefficients')
    print('Minimum unnormalized coefficient', Rat(minimum, SCALE*UNIT))
    print('Unused forms', sorted(set(range(width))-used))


def check():
    verify(basis(), CERT, 1782)


if __name__ == '__main__':
    check()
