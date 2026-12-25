"""Check the six ordered extrema by direct expansion and physical masks."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import factorial, prod
from random import Random

import core_band
from dense_quintic_checks import var
from reservation_bound_checks import combine
import scan_ratio as cert
import shifted_bypass
import window_sheet
from window_sheet_checks import samples


def mul(key):
    return factorial(len(key))//prod(factorial(k) for k in Counter(key).values())


def replay():
    b, z, f, y, d, l = map(var, range(6))
    h = (2*(b+z+f+l+2*d)+3*y)*Q(1000, 1577)
    v = y+Q(141, 1000)*h
    R, L = z+Q(1, 2)*v, l+d+d+v
    G = f+L
    X, mu = L-v, G+v
    t, B = mu-R, h-mu
    A = Q(15, 4)*h-Q(3, 8)*G-Q(9, 16)*(R+L)
    A += Q(3, 23504)*(12*G+69*R-57*L)+Q(1, 100000)*h
    price = 720*223*h-(56*45+167*75)*G-(56*405+167*902)*R+167*443*v
    forms = [B, f+v-R, A-Q(744, 200)*h+Q(138, 200)*G+Q(145, 200)*R,
             A-Q(18, 5)*h+Q(3, 8)*G+Q(14, 25)*R,
             A-Q(149, 50)*h-G+Q(6, 5)*X, A-Q(1, 44600)*price]
    base = (Q(7, 2)*h+G-A)*h**4+X*(Q(9, 2)*t-9*mu)*h**3
    K = Q(7, 2)*h*h-Q(3, 2)*X*(h+mu)
    rows = list(combinations_with_replacement(range(6), 4))
    results = []
    for i, j in [(0, 0), (1, 0), (1, 1)]:
        a, c = (mu*(1-i)-Q(9, 4)*t), (mu*(1-j)-Q(9, 4)*t)
        bilinear = (1+i*j)*t*h*h+Q(3, 2)*t*t*h
        bilinear += ((1+i)*B-R)*(K+j*h*h)+((1+j)*B-R)*(K+i*h*h)
        for n, m in [(X, X), (d+d, d)]:
            results.append(base+(a*n+c*m)*h**3+bilinear*n*m)
    for row in cert.FILE.read_text().splitlines():
        case, i, j, c = map(int, row.split())
        assert c > 0
        k = rows[i]
        for (idx,), value in forms[j].items():
            results[case][tuple(sorted((*k, idx)))] -= Q(c*mul(k), 10**10)*value
    assert all(len(p) == 252 and all(len(k) == 5 for k in p) for p in results)
    least = min(Q(v, mul(k)) for p in results for k, v in p.items())
    assert least > Q(1, 1000)
    print('Independent minimum', least)


def windows():
    words = samples()
    ids = {v: i for i, v in enumerate({w[:-1] for w in words})}
    edges = []
    for path, (flags, off) in words.items():
        positive = tuple(int(i > 0) for i, a, b in path)
        g, arrow, _ = path[-1]
        r = int(positive[-2:] == (0, 1))
        a = int(positive[-3:] == (0, 1, 0))
        b = int(positive[-4:] == (0, 1, 1, 0))
        k = int(positive[-5:] == (1, 1, 1, 1, 0))
        gs = [1]*8+[i if i != 2 else (7*t+2) % 23+2 for t, i in enumerate(flags)]+[1]*8
        pos = 8+off+3
        n, m = [tuple(mask[j][pos] for j in (5, 28, 15, 37))
                for mask, shifts in shifted_bypass.masks(gs)]
        slacks = (int(g == 1 or (g == 2 and arrow != 0))-r,
                  2*r-a-int(g == 2 and arrow != 0), r-a-b-k,
                  m[0]+m[1]-n[0], n[2]-n[3], n[0]+n[1]-m[0], m[2]-m[3])
        edges.append((ids[path[:-1]], ids[path[1:]], slacks))
    assert len(edges) == 10267
    for j in range(7):
        p = [0]*len(ids)
        for _ in p:
            prev = list(p)
            for a, b, x in edges:
                p[a] = min(p[a], p[b]+x[j])
            if p == prev:
                break
        assert all(p[a] <= p[b]+x[j] for a, b, x in edges), j
    print(len(edges)*7, 'direct window checks')


def test(z):
    h, x, g, r, v = z[:5]
    n, m, u, w = [z[i] for i in (29, 315, 61, 347)]
    q = [h-g-r, r-Q(v, 2), g-x-v, v-cert.CUT*h, 0, x]
    assert min(cert.slacks(z)) >= 0
    assert cert.unpack(q) == (h, g, r, x+v, v, x, 0)
    lines = list(core_band.affine(z))
    A = cert.dense.target(h, g, r, x+v)
    assert cert.forms(q)[2:5] == tuple(A-lines[i] for i in (0, 1, 33))
    assert cert.forms(q)[5] >= A-(56*lines[18]+167*lines[19])/223
    val = cert.lower(h, g, r, x+v, v, x, n, m, u, w)
    assert val <= (h*window_sheet.score(z)-A)*h**4
    if q[3] >= 0:
        assert max(*lines, h*window_sheet.score(z)) >= A
        return 1
    return 0


def trials():
    rng = Random(299)
    examples = [{''.join(s)+'1': 1} for j in range(6) for s in product('012', repeat=j)]
    examples.extend({''.join(rng.choices('012', k=rng.randint(4, 20)))+'1':
                     rng.randint(1, 1000) for _ in range(3)} for i in range(160))
    examples.extend([{'0': 1}, {'2': 1}, {'202': 2, '0': 9, '22022': 1}])
    count = sum(test(combine(e)) for e in examples)
    assert count > 100
    print(len(examples), 'physical comparisons,', count, 'above threshold')


if __name__ == '__main__':
    replay()
    trials()
    windows()
