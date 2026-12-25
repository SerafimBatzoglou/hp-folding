"""Price the 66 scan changes on an interval with a specified matching cap."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as powers
from math import lcm, prod
from pathlib import Path

from dense_quintic_checks import Poly, var
from paired_cubic import COMMON, conditions, Form, potentials
from scan_budget import deviations
import scan_cone
from scan_ratio_checks import mul
import sparse_perturbation as old
import zero_match as zm

if not __debug__:
    raise RuntimeError('Enable assertions')

FILE = Path(__file__).with_name('vertex_prices_weights.txt')
SCALE = 10**12


def rays():
    return [tuple(Q(x, r[0]) for x in r) for r, w in scan_cone.examples() if w != '0222']


def read(path=FILE):
    data = {}
    for line in path.read_text().splitlines():
        tag, *args = line.split()
        if tag == '@':
            l, b, cap, n = map(Q, args)
            assert n in (10, 11) and 0 < cap <= Q(1, 20)
            assert (l, b) in zm.BANDS and (l, b) not in data
            n = int(n)
            rows, sub = {'G': [], 'B': [], 'F': []}, []
            data[l, b] = cap, n, rows, sub
            pairs = list(powers(range(n), 2))
            continue
        a = list(map(int, args))
        if tag in rows:
            width = {'G': 1, 'B': 10, 'F': n+15}[tag]
            assert len(a) >= width
            head = tuple(Q(x, SCALE) for x in a[:width])
            extra = tuple((i, Q(w, SCALE)) for i, w in zip(a[width::2], a[width+1::2], strict=True))
            assert all(0 <= i < 41 and w >= 0 for i, w in extra)
            rows[tag].append((head, extra))
        elif tag == 'S':
            k, w, *u = a
            assert 0 <= k < 2*n+2 and w >= 0 and len(u) == n
            sub.append((k, Q(w, SCALE*10**8), tuple(u)))
        else:
            if tag == 'P':
                i, j, k, w = a
                assert 0 <= i <= j <= k < 2*n+2
            else:
                assert tag == 'L'
                p, k, w = a
                assert 0 <= p < len(pairs) and 0 <= k < n+2
                i, j = (x+n+2 for x in pairs[p])
            assert w >= 0
            sub.append((k, Q(w, SCALE), (i, j)))
    assert data
    if path == FILE:
        assert tuple(data) == zm.BANDS
        assert all(cap == Q(1, 200) for cap, *_ in data.values())
    for cap, n, r, _ in data.values():
        assert (len(r['G']), len(r['B']), len(r['F'])) == (231, 660, n*(n+1)//2)
    return data


def linear(v, rows):
    return sum((w*x for w, x in zip(v, rows, strict=True) if w), Form())


def split(band, n):
    zero = [([0]*10, []) for _ in zm.PAIRS], []
    pure, aux = old.expansion(band, zero)
    z = [Form({k: 1}) for k in range(780)]
    delta = deviations()
    h, x, g, r, v = z[:5]
    M = r-(delta[1]+delta[2])*Q(1, 2)
    m = [(z[k]+z[k+286])*Q(1, 2) for k in (29, 52, 71, 187, 199, 203)]
    Y = [h, x, g, M, *m]
    b = band[1]
    p = [h-g*(1/b), M*(1/b), (g-x-M-m[0])*(1/b),
         *((m[i]-m[i+1])*((i+2)/b) for i in range(5)), m[-1]*(7/b), (x-sum(m))*(1/b)]
    if n == 11:
        Y.append((delta[3]+delta[4])*10)
    columns = [*p, *delta]
    main = Poly()
    D = {pair: Form() for pair in powers(range(n), 2)}
    B = [[Form() for _ in range(15)] for i in range(10)]
    high = [[Form() for _ in range(15)] for _ in range(15)]
    for (i, j, k), w in pure.items():
        if k < 10:
            main[i, j, k] = w
        elif j < 10:
            D[i, j] += w*delta[k-10]
        else:
            high[j-10][k-10] += w*columns[i]
    for (i, j, k), w in aux.items():
        u = w*z[k-25]
        if j < 10:
            D[i, j] += u
        elif i < 10:
            B[i][j-10] += u
            if n == 11 and j in (13, 14):
                D[i, 10] += Q(1, 20)*u
        else:
            high[i-10][j-10] += u
    return main, D, B, high, p, Y, delta


def signed(test, extra, E):
    return test+sum((w*E[i] for i, w in extra), Form())


def program(band, table):
    cap, n, rows, sub = table
    main, D, B, high, mass, Y, delta = split(band, n)
    hs = [conditions([int(i == j) for j in range(780)], band, 0, cap) for i in COMMON]
    E = [Form(zip(COMMON, vals)) for vals in zip(*hs, strict=True)]
    def signed_axis(i):
        return (i, 1) if i < 15 else (i-6, -1)
    R = rays()
    mat = [[0]*21 for _ in range(21)]
    for (i, j), ((w,), extra) in zip(powers(range(21), 2), rows['G'], strict=True):
        k, a = signed_axis(i)
        l, b = signed_axis(j)
        f = (high[k][l]+high[l][k])*Q(a*b, 2)
        yield signed(f-w*Y[0], extra, E)
        mat[i][j] = mat[j][i] = w
    parts = [list(r[:9])+[max(0, d) for d in r[9:]]+[max(0, -d) for d in r[9:]] for r in R]
    loss = []
    for u in parts:
        cost = [sum(x*y for x, y in zip(row, u, strict=True) if y) for row in mat]
        loss.append(min([0]+[sum(x*y for x, y in zip(cost, t, strict=True) if y) for t in parts]))
    prices = [[None]*66 for i in range(10)]
    for idx, (w, terms) in enumerate(rows['B']):
        i, l = divmod(idx, 66)
        r = list(R[l])
        if n == 11:
            mean = (r[3]+r[4])/2
            r[3] -= mean
            r[4] -= mean
        yield signed(linear(r, B[i])-linear(w, mass), terms, E)
        prices[i][l] = [a+cap*loss[l] for a in w]

    q = list(map(var, range(n)))
    h = sum(q[:10], Poly())
    lifted = [zm.features(u, band) for u in zm.UNITS]
    y = [sum((w*x for w, x in zip(row, q[:10], strict=True)), Poly())
         for row in zip(*lifted, strict=True)]
    if n == 11:
        y.append(q[10])
    minimum = None
    for (i, j), (head, extra) in zip(D, rows['F'], strict=True):
        a, c = head[:n], head[n:]
        yield signed(D[i, j]-linear(a, Y)+linear(c, delta), extra, E)
        for k, r in enumerate(R):
            paid = 0 if j >= 10 else prices[i][k][j]+(prices[j][k][i] if i != j else 0)
            gap = paid-scan_cone.dot(c, r)
            assert gap >= 0, (i, j, k, float(gap))
            minimum = gap if minimum is None else min(gap, minimum)
        main += q[i]*q[j]*sum((w*x for w, x in zip(a, y, strict=True)), Poly())
    oldforms = [zm.forms(u, band)[:12] for u in zm.UNITS]
    forms = [sum((w*x for w, x in zip(row, q[:10], strict=True)), Poly())
             for row in zip(*oldforms, strict=True)]
    for j in range(7, 12):
        forms[j] += 2*cap*h
    if n == 11:
        forms.append(20*cap*h-q[10])
    forms.extend(q)
    for k, w, ids in sub:
        square = prod(forms[j] for j in ids) if len(ids) == 2 else sum(
            (x*v for x, v in zip(q, ids, strict=True)), Poly())**2
        main -= w*forms[k]*square
    low = min(main.get(k, 0)*Q(1, mul(k)) for k in powers(range(n), 3))
    assert low > 0, (band, low)
    print(band, 'cap', cap, 'ray minimum', float(minimum), 'coefficient minimum', float(low), flush=True)


def verify(data):
    edges = zm.base.fourth_run_profile.graph()
    counter = 0
    for band, table in data.items():
        for j, row in enumerate(program(band, table)):
            den = lcm(*(w.denominator for w in row.values()))
            terms = [(k, int(w*den)) for k, w in row.items() if w]
            assert potentials([(a, b, sum(w*z[k] for k, w in terms)) for a, b, z in edges]), (band, j)
            counter += 1
    print(counter, 'supports,', counter*len(edges), 'arc checks')


if __name__ == '__main__':
    verify(read())
