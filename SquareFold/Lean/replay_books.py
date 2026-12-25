"""Independent physical spot tests of every path in the small Lean books.

This reads the printed Lean data. It imports neither the generator nor
the reference folding implementation. It checks three completions per
leaf, not all infinitely many lengths. The universal proof is in Lean.
"""
from collections import Counter
from itertools import accumulate, combinations
from math import comb, isqrt
from pathlib import Path
import re


def points(v, *destinations):
    x, y = v
    out = []
    for a, b in destinations:
        assert a == x or b == y
        while (x, y) != (a, b):
            x += (a > x) - (a < x)
            y += (b > y) - (b < y)
            out.append((x, y))
    return out


def arm(v, sign, d, h, start):
    x, y = v
    assert d >= h and (d-h) % 2 == 0
    s, z = x+sign*((d-h)//2), y+start
    return points(v, (x, z), (s, z), (s, z+1), (x, z+1), (x, y+h))


def contact_count(vertices, marked):
    # Examine every undirected grid edge once. The time of a marked
    # neighbor distinguishes contacts from the two backbone directions.
    indices = {vertices[i]: i for i in marked}
    size = len(vertices)
    score = 0
    for (x, y), i in indices.items():
        for site in ((x+1,y),(x,y+1)):
            j = indices.get(site)
            if j is not None and 1 < abs(j-i) < size-1:
                score += 1
    return score


def check(gaps, ranks):
    N = sum(gaps)
    T = list(accumulate(gaps, initial=0))[:-1]
    a, b, *steps = ranks
    i, j = T[int(a)], T[int(b)]
    vertices = [None]*N

    def put(t, p):
        assert vertices[t % N] is None
        vertices[t % N] = p

    put(i, (0, 0))
    outer = (i-j) % N
    h = outer//2
    for t, p in enumerate(points((0, 0), (0, -h), (1, -h), (1, 0)), 1):
        put(i-t, p)
    left = right = True
    for name, a, b in zip(*[iter(steps)]*3, strict=True):
        u, v = T[int(a)], T[int(b)]
        d, e = (u-i) % N, (j-v) % N
        x, y = vertices[i]
        assert vertices[j] == (x+1, y)
        if name == 'slide':
            lpath = points(vertices[i], (x+1-d//2, y), (x+1-d//2, y+1), (x+1, y+1))
            rpath = points(vertices[j], (x+1+e//2, y), (x+1+e//2, y+1), (x+2, y+1))
            left, right = False, e == 2
        elif name == 'left':
            lpath = points(vertices[i], (x-d//2, y), (x-d//2, y+1), (x-1, y+1))
            rpath = points(vertices[j], (x+e//2, y), (x+e//2, y+1), (x, y+1))
            left, right = d == 2, False
        else:
            height = {'link': 2, 'low': 3, 'high': 4, 'swap': 1}[name]
            ls, rs = (int(not left), int(not right)) if name == 'link' else (height//3,)*2
            lpath = arm(vertices[i], -1, d, height, ls)
            rpath = arm(vertices[j], 1, e, height, rs)
            left, right = ls < height-1 or d == height, rs < height-1 or e == height
        assert len(lpath) == d and len(rpath) == e
        for t, p in enumerate(lpath, 1):
            put(i+t, p)
        for t, p in enumerate(rpath, 1):
            put(j-t, p)
        i, j = u, v
    x, y = vertices[i]
    h = ((j-i) % N)//2
    for t, p in enumerate(points((x, y), (x, y+h), (x+1, y+h), (x+1, y))[:-1], 1):
        put(i+t, p)
    assert None not in vertices and len(set(vertices)) == N
    def adjacent(i, j):
        x,y = vertices[i]
        u,v = vertices[j]
        return abs(x-u) + abs(y-v) == 1
    assert all(adjacent(i-1, i) for i in range(N))
    return contact_count(vertices, T)


def replay(path):
    balanced = path.stem.startswith('Balanced')
    total = Counter()
    orders = set()

    def visit(k, r, colors, units, longs):
        key = next(tokens)
        if key == '.dead':
            assert r > k
        elif key.startswith('.drop'):
            shift = int(key.split()[1])
            # Rotate the largest possible extension of the known ones.
            high = colors.union(range(k) if r else ())
            assert sum(1 << ((i-shift) % n) for i in high) < sum(1 << i for i in colors)
            total['pruned'] += 1
        elif key == '.fork':
            visit(k-1, r, colors, units, longs)
            visit(k-1, r-1, colors | {k-1}, units, longs)
        elif key == '.row':
            assert not r and len(colors) == m and colors not in orders
            orders.add(colors)
            visit(k, r, colors, units, longs)
        elif key.startswith('.branch'):
            i = int(key.split()[1])
            assert i not in units | longs
            visit(k, r, colors, units | {i}, longs)
            visit(k, r, colors, units, longs | {i})
        elif key == '.impossible':
            assert len(units) == n
        else:
            assert key.startswith('.leaf')
            ranks = re.findall(r'[0-9]+|link|low|swap|slide', key)
            total['paths'] += 1
            for variant in (0, 1, 2):
                gaps = []
                for i in range(n):
                    odd = (i in colors) != ((i+1) % n in colors)
                    if i in units:
                        assert odd
                    if odd and (i in units or (i not in longs and variant == 0)):
                        gaps.append(1)
                    else:
                        gaps.append(2+odd+2*(0 if variant < 2 else (5*i+7) % 13))
                if gaps.count(1) == n:
                    # A real word has a nonunit seam. Complete a free
                    # gap with the least nonunit odd value.
                    gaps[next(i for i in range(n) if i not in units)] = 3
                    total['seams'] += 1
                score = check(gaps, ranks)
                u = gaps.count(1)
                cap = 2*m+2
                if m <= 6 and j < 2:
                    cap = min(n+1, m*(n-m)-u, 2*n-isqrt(4*n-1)-1-u)
                assert 8*score >= 3*cap, (path, gaps, ranks, score, cap)
                total['drawings'] += 1

    source = path.read_text()
    header = (r'Complete (\d+) \(request (\d+) (\d+) \d+\) (\d+) (\d+) '
              r'\[([^\]]*)\] := by\s+refine ⟨(.*?), \?_⟩')
    if balanced:
        header = (r'Batch (\d+) (\d+)() (\d+) (\d+) '
                  r'\[([^\]]*)\] := by\s+refine ⟨(.*?), \?_⟩')
    for entry in re.finditer(header, source, re.S):
        n, m, j, k, r = (int(s or '0') for s in entry.groups()[:5])
        fixed = frozenset(map(int, re.findall(r'\d+', entry[6])))
        tokens = iter(re.findall(r'\.leaf ⟨[^\]]*\]⟩|\.(?:branch|drop) \d+|\.(?:dead|fork|row|impossible)', entry[7]))
        visit(k, r, fixed, set(), set())
        assert next(tokens, None) is None
    if balanced:
        # Compare all bit rotations of every balanced word, independently
        # of how the prefix tree chose its pruning witnesses.
        def minimum(pos):
            word = ''.join('1' if i in pos else '0' for i in reversed(range(n)))
            return all(word <= word[i:]+word[:i] for i in range(1, n))
        expected = {frozenset(p) for p in combinations(range(n), m) if minimum(p)}
        assert orders == expected
    else:
        assert len(orders) == comb(n, m)
    total['orders'] = len(orders)
    return total


if __name__ == '__main__':
    assert __debug__
    totals = Counter()
    base = Path(__file__).with_name('SquareFold')
    for path in sorted([*base.glob('Cases[456]_?.lean'), *base.glob('Balanced[789].lean')]):
        figures = replay(path)
        print(path.stem, dict(figures))
        totals.update(figures)
    print('total', dict(totals))
