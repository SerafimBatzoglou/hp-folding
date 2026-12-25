"""Physical regression for Triples.lean, independent of the generator.

Read only the displayed quadruples. Draw the entire ring, including its
closing step, and recount actual non-backbone H pairs. The abstract set
includes some rings whose gaps cannot accommodate physical padding.
"""
from itertools import combinations, product, accumulate
from math import isqrt
from pathlib import Path
import re


def tables():
    for line in Path(__file__).with_name('SquareFold').joinpath('Triples.lean').read_text().splitlines():
        if line.startswith('def book'):
            n = int(line[8])
        if line.startswith('  | ') and '_' not in line:
            left, data = line.split(' => ')
            colors = tuple(map(int, left[4:].split(',')))
            plans = [tuple(map(int, s.split(','))) for s in re.findall('⟨([^⟩]*)⟩', data)]
            assert len(plans) in (1, 2)
            yield (n, colors), plans


def draw(gaps, ranks):
    period = sum(gaps)
    times = [0, *accumulate(gaps[:-1])]
    a, x, y, b = (times[i] for i in ranks)
    d, u, e, v = ((x-a) % period, (y-x) % period, (b-y) % period, (a-b) % period)
    assert d+u+e+v == period and u % 2 == v % 2 == 1 and d % 2 == e % 2
    shift = int(d % 2 == 0)
    walk = [(0, 0)]

    def go(i, j):
        p, q = walk[-1]
        assert p == i or q == j
        while (p, q) != (i, j):
            p += (i > p) - (i < p)
            q += (j > q) - (j < q)
            walk.append((p, q))

    go(-(d-1)//2 if d % 2 else 1-d//2, 0)
    go(walk[-1][0], 1)
    go(shift, 1)
    go(shift, 1+u//2)
    go(shift+1, 1+u//2)
    go(shift+1, 1)
    go(1+e//2, 1)
    go(1+e//2, 0)
    go(1, 0)
    go(1, -(v//2))
    go(0, -(v//2))
    go(0, 0)
    assert len(walk) == period+1 and walk.pop() == (0, 0)
    assert len(set(walk)) == period
    ix = [(i-a) % period for i in times]
    return sum(1 for i, j in combinations(ix, 2)
               if 1 < abs(i-j) < period-1
               and sum(abs(l-r) for l, r in zip(walk[i], walk[j])) == 1)


def main():
    assert __debug__
    books = dict(tables())
    assert len(books) == 111
    rings = drawings = 0
    for n in (6, 7, 8):
        for colors in combinations(range(n), 3):
            options = [(2, 4) if (i in colors) == ((i+1) % n in colors) else (1, 3)
                       for i in range(n)]
            for gaps in product(*options):
                u = gaps.count(1)
                if u == n:
                    continue
                bound = min(n+1, 3*(n-3)-u, 2*n-isqrt(4*n-1)-1-u) if n < 8 else 8
                scores = [draw(gaps, p) for p in books[n, colors]]
                assert 8*max(scores) >= 3*bound, (colors, gaps, scores)
                drawings += len(scores)
                rings += 1
    print(f'{len(books)} color orders, {rings} rings, {drawings} drawings passed')


if __name__ == '__main__':
    main()
