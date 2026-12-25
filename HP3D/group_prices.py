"""Keep the average number of lost group starts and two match rates."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as powers
from math import prod
from pathlib import Path

from dense_quintic_checks import Poly, var
import pattern_pairs as pp
from run_capacity import demand
from scan_ratio_checks import mul
import vertex_prices as vp
import zero_match as zm

if not __debug__:
    raise RuntimeError('Enable assertions')

FILE = Path(__file__).with_name('group_prices_weights.txt')
N = 13
PAIRS = tuple(powers(range(N), 2))
OFFSET = 23


def read(path=FILE, *, isolated=False, reserved=False):
    assert isolated or not reserved
    width = N+int(isolated)+int(reserved)
    offset = OFFSET+2*int(isolated)+3*int(reserved)
    pairs = tuple(powers(range(width), 2))
    data = {}
    for line in path.read_text().splitlines():
        tag, *args = line.split()
        if tag == '@':
            lo, hi, start, stop, low_u, high_u = map(Q, args)
            assert (lo, hi) in zm.BANDS
            assert pp.LOW <= start < stop <= pp.HIGH
            assert 0 <= low_u < high_u <= pp.HIGH
            key = ((lo, hi), start, stop, low_u, high_u)
            assert key not in data
            data[key] = rows, sub = [], []
            continue
        a = list(map(int, args))
        if tag == 'F':
            rows.append(pp.parse(a, width+15, 50))
        elif tag == 'S':
            k, w, *u = a
            assert 0 <= k < offset+width and w >= 0 and len(u) == width
            sub.append((k, Q(w, pp.SCALE*10**8), tuple(u)))
        else:
            if tag == 'P':
                i, j, k, w = a
                assert 0 <= i <= j <= k < offset+width
            else:
                assert tag == 'L'
                p, k, w = a
                assert 0 <= p < len(pairs) and 0 <= k < offset
                i, j = (x+offset for x in pairs[p])
            assert w >= 0
            sub.append((k, Q(w, pp.SCALE), (i, j)))
    assert data and all(len(t[0]) == len(pairs) for t in data.values())
    if path == FILE:
        mid = Q(3, 200)
        assert set(data) == {(zm.BANDS[0], pp.LOW, pp.HIGH, a, b)
                             for a, b in [(0, mid), (mid, pp.HIGH)]}
    return data


def forms(q, key, axis=0):
    band, start, stop, low_u, high_u = key
    def project(rows):
        return [sum((a*x for a, x in zip(row, q[:10], strict=True)), Poly())
                for row in zip(*rows, strict=True)]
    y = project(zm.features(u, band) for u in zm.UNITS)
    T = project(zm.forms(u, band)[:12] for u in zm.UNITS)
    h, x, g, M, n = y[:5]
    active = [i*Q(1, 20) for i in q[10:13]]
    active[axis] += low_u*h
    long, W, B = active
    short = q[13]*Q(1, 20) if len(q) >= 14 else Poly()
    U = long+short
    v = U+W
    K = (Q(145, 200), Q(112, 200), 0, 0, Q(-347, 256), Q(427, 200),
         Q(157, 60), Q(37, 15), Q(216, 96))
    for j, k in enumerate(K, 3):
        T[j] += (k-Q(9, 16)+Q(207, 23504))*B-(Q(9, 16)+Q(171, 23504))*v
    T.extend((g-x-v, h-g-M-B, g-x-M-n, n-U, B-U+W, v-B, M+B-Q(1, 2)*v,
              g-Q(164962, 10**6)*h-Q(1499, 10**4)*v,
              20*(stop*h-v), 20*(v-start*h), 20*(high_u*h-active[axis])))
    assert len(T) == OFFSET
    if len(q) >= 14:
        T.extend((n-y[5]-short, y[5]-long))
    if len(q) == 15:
        a = q[14]*Q(1, 20)
        T.extend((20*(W-a), M-a, g-x-M-n-W+a))
    return y+q[10:], T+q

def comparison(key, table, cert):
    band, start, stop, low_u, high_u = key
    rows, sub = cert
    isolated = len(table['H'][0]) == 4
    axis = table.get('axis', 0)
    assert axis in (0, 1, 2) and (not axis or isolated)
    width = len(rows[0][0])-15
    assert width in ((14, 15) if isolated else (13,))
    main, D, L, _, _, Y, delta = vp.split(band, width)
    h, x, _, _, *m = Y
    U = Q(1, 2)*(delta[3]+delta[4])
    V = delta[0]
    B = Q(1, 2)*(delta[1]+delta[2])
    g, M = Y[2:4]
    yield from (g-x-V, h-g-M-B, g-x-M-m[0], m[0]-U, B-2*U+V, V-B, M+B-Q(1, 2)*V)
    assert Q(460858228065371, 2793707483675000) >= Q(164962, 10**6)
    assert Q(418829443200000, 2793707483675000) >= Q(1499, 10**4)
    short = (delta[5]+delta[6])*Q(1, 2) if isolated else pp.Form()
    long = U-short
    active = [long, V-U, B]
    Y.extend(20*t for t in active)
    Y[10+axis] -= 20*low_u*h
    if isolated:
        yield m[0]-m[1]-short
        yield m[1]-long
        Y.append(20*short)
    if width == 15:
        a = (delta[7]+delta[8])*Q(1, 2)
        yield V-U-a
        yield M-a
        yield g-x-M-m[0]-V+U+a
        Y.append(20*a)
    E = pp.domain(band, start, stop)
    E.extend((low_u*h-active[axis], active[axis]-high_u*h))
    E.extend(2*(m[i+1]-m[i]) for i in range(5))
    E.extend((-2*m[-1], 2*(sum(m)-x)))
    assert len(E) == 50
    for i in range(10):
        for a, d in enumerate(pp.anchors(isolated)):
            D[i, 10+a] = Q(1, 20)*vp.linear(d, L[i])
    for i, j in zm.PAIRS:
        D[i, j] += 20*low_u*(D[i, 10+axis]+(i != j)*D[j, 10+axis])

    def price(i, j, k):
        if i >= 10 or j >= 14 or (j == 12 and not isolated):
            return 0
        b = table['H'][k]
        if isinstance(table['B'][k][0], tuple):
            def entry(a, c):
                w = table['B'][67*a+k][0]
                return w[c]+(low_u*(20*w[10+axis]+b[axis]) if c < 10 else 0)
            coef = entry(i, j)
            if j >= 10:
                return coef+b[j-10]/20
            return coef+(i != j)*entry(j, i)
        if j >= 10:
            return b[j-10]/20
        def one(t):
            return table['B'][67*t+k][0]+low_u*b[axis]
        return one(i)+(i != j)*one(j)

    R = pp.rays()
    demands = list(map(demand, R))
    q = list(map(var, range(width)))
    y, T = forms(q, key, axis)
    least = None
    for (i, j), (head, extra) in zip(powers(range(width), 2), rows, strict=True):
        a, c = head[:width], head[width:]
        yield vp.signed(D[i, j]-vp.linear(a, Y)+vp.linear(c, delta), extra, E)
        for k, r in enumerate(R):
            fee = sum(w*demands[k][l-43] for l, w in extra if l >= 43)
            gap = price(i, j, k)-pp.scan_cone.dot(c, r)+fee
            assert gap >= 0, (i, j, k, gap)
            least = gap if least is None else min(least, gap)
        main += q[i]*q[j]*sum((w*t for w, t in zip(a, y, strict=True)), Poly())
    for k, w, ids in sub:
        rem = prod(T[j] for j in ids) if len(ids) == 2 else sum(
            (x*v for x, v in zip(q, ids, strict=True)), Poly())**2
        main -= w*T[k]*rem
    low = min(main.get(k, 0)*Q(1, mul(k)) for k in powers(range(width), 3))
    assert low > 0, (key, float(low))
    print(key, 'ray minimum', float(least), 'coefficient minimum', float(low), flush=True)


if __name__ == '__main__':
    prices = pp.prices()
    for key, cert in read().items():
        pp.verify(comparison(key, prices[key[0]], cert))
