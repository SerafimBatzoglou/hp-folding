"""Eleven masses on unrestricted profiles. See RESERVATION_MASSES.md."""
from collections import Counter
from pathlib import Path

import buffered_graph
import fourth_run_profile
import unmatched_graph
import window_sheet

if not __debug__:
    raise RuntimeError('Enable assertions')

LENGTHS = (*unmatched_graph.LENGTHS, 1)
TABLE = Path(__file__).with_name('reservation_limits.txt')
PLUS = {28, 31, 39, 42, 61, 64, 66, 86, 120, 121, 126, 127, 140, 149, 150,
        153, 155, 160, 161, 164, 167, 168, 169, 170, 176, 177, 178, 179}
MINUS = {30, 32, 40, 43, 60, 67, 87, 128, 129, 136, 142, 146, 154, 157,
         158, 162, 165, 166, 171, 181, 598, 604, 610}


def mirror(j):
    return j+286 if j < 310 else j+92


def limits():
    indices = tuple(window_sheet.col(0, i) for i in window_sheet.masks())
    records = {}
    for j, line in zip(indices, TABLE.read_text().splitlines(), strict=True):
        col, a, b = line.split()
        assert j == int(col)
        values = tuple(None if v == '*' else int(v) for v in (a, b))
        assert values[0] is None or -3 <= values[0] <= 0
        assert values[1] is None or 0 <= values[1] <= 4
        records[j] = records[mirror(j)] = values
    assert set(records) == {j for _, js in window_sheet.terms() for j in js}
    return records


def basis():
    M = unmatched_graph.model()[0]
    extra = tuple(a-2*b-c for a, b, c in zip(buffered_graph.period(), M[0], M[2]))
    return [*M, extra]


def scan(z, offset):
    """Intensities on aggregate counts. On arc labels they may be signed."""
    h, x, g, _, v = z[:5]
    m = g+v
    r, b = m-z[offset+27], x-z[offset+26]
    a = (b-z[offset+52], *(z[offset+i] for i in (34, 36, 44, 202)))
    d = b-sum(a)
    excess = x-6*d-sum(k*j for k, j in enumerate(a, 1))
    return (h-m-r, excess, r, *a, d, m-x-r-b-v, v)


def twice(z):
    return tuple(a+b for a, b in zip(scan(z, 0), scan(z, 286)))


def twice_error(z, q):
    return (2*(z[3]-z[2])+z[27]+z[313]-z[40]-z[326]
            +2*(z[120]+z[406]-q[0]+q[10]))


def slacks(z, B, records, refine=False, directional=False):
    q = twice(z)
    assert sum(a*b for a, b in zip(q, LENGTHS)) == 2*z[0]
    yield from scan(z, 0)
    yield from scan(z, 286)
    for off in (0, 286):
        yield z[134+off]-z[1]-z[4]
        yield 2*z[137+off]-z[26]-z[312]
    if directional:
        for off in (0, 286):
            t = scan(z, off)
            for j in (window_sheet.col(0, i) for i in window_sheet.masks()):
                if None in records[j]:
                    continue
                col = mirror(j) if off else j
                d = z[col]-sum(c*t[i] for i, c in B[col])
                yield d+z[4]*(j in MINUS)
                yield z[4]*(j in PLUS)-d
    if refine:
        e = twice_error(z, q)
        yield e
        yield 8*z[4]-e
    for j, (low, high) in records.items():
        y = 2*z[j]-sum(c*q[i] for i, c in B[j])
        if refine and None not in (low, high):
            yield e-y
            yield e+y
        if low is not None:
            yield y-low*z[4]
        if high is not None:
            yield high*z[4]-y


def verify(refine=False, directional=False):
    E = fourth_run_profile.graph()
    assert len(E) == 2621
    records = limits()
    M = basis()
    B = {j: [(i, m[j]) for i, m in enumerate(M) if m[j]] for j in records}
    assert not PLUS & MINUS and all(None not in records[j] for j in PLUS | MINUS)
    data = [tuple(slacks(z, B, records, refine, directional)) for _, _, z in E]
    count = depth = 0
    for col in zip(*data, strict=True):
        rows = [(i, j, c) for (i, j, _), c in zip(E, col)]
        d = [0]*784
        for k in range(len(d)):
            changed = False
            for i, j, w in rows:
                if d[j] > d[i]+w:
                    d[j] = d[i]+w
                    changed = True
            if not changed:
                break
        assert all(c+d[i] >= d[j] for i, j, c in rows), count
        count += 1
        depth = max(depth, k)
    print(count, 'inequalities,', len(E)*count, 'arc checks, maximum passes', depth)
    print(Counter('exact' if p == (0, 0) else p.count(None) for p in records.values()))
    histogram = Counter()
    for c, js in window_sheet.terms():
        k = sum(None in records[j] for j in js)
        assert c > 0 or k == 0
        histogram[k] += 1
    assert histogram == {0: 106, 1: 200, 2: 36, 3: 4}
    print('Products by number of positions without two bounds', histogram)


if __name__ == '__main__':
    verify()
