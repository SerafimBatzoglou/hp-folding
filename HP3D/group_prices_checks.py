"""Recompute the pair supports by direct multiplication and check the raw graph."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as powers
from math import prod

from dense_quintic_checks import Poly, var
import group_prices as alg
import pattern_pairs_checks as raw
from scan_ratio_checks import mul
from slot_cubic_checks import combine, price

if not __debug__:
    raise RuntimeError('Enable assertions')


def forms(tx, key, axis=0):
    (l, b), start, stop, lo, hi = key
    h = sum(tx[:10], Poly())
    M, g = b*tx[1], b*(h-tx[0])
    exact = [tx[i+2]*(b/(i+1)) for i in range(1, 7)]
    x = sum((i*a for i, a in enumerate(exact, 1)), Poly())+b*tx[9]
    counts = [sum(exact[i:], Poly()) for i in range(6)]
    assert not any((g-M-x-counts[0]-b*tx[2]).values())
    U, W, B = [Q(1, 20)*y for y in tx[10:13]]
    U += (axis == 0)*lo*h
    W += (axis == 1)*lo*h
    B += (axis == 2)*lo*h
    long = U
    if len(tx) >= 14:
        U += Q(1, 20)*tx[13]
    R = M+B
    v = U+W
    A = price(h, x, g, R, v)
    t = [h-g, g-l*h, b*h-g, A-Q(1, 200)*(744*h-138*g-145*R),
         A-Q(1, 200)*(720*h-75*g-112*R), A-Q(1, 50)*(149*h+50*g-60*x),
         A-Q(1, 12)*(35*h+12*g-9*x), A-Q(543, 128)*(h-g)-Q(347, 256)*R,
         A-Q(8877, 2000)*h+Q(827, 200)*g+Q(427, 200)*R,
         A-Q(1, 60)*(205*h+9*g-157*R), A-Q(1, 15)*(49*h+6*g-37*R),
         A-Q(1, 96)*(311*h+41*g-216*R), g-x-v, h-g-R, b*tx[2], counts[0]-U,
         B+v-2*U, v-B, R-Q(1, 2)*v, g-Q(82481, 500000)*h-Q(1499, 10000)*v,
         20*(stop*h-v), 20*(v-start*h), 20*(hi-lo)*h-tx[10+axis]]
    if len(tx) >= 14:
        t.extend((exact[0]-(U-long), counts[1]-long))
    if len(tx) == 15:
        a = tx[14]*Q(1, 20)
        t.extend((20*W-tx[14], M-a, b*tx[2]-W+a))
    return [h, x, g, M, *counts, *tx[10:]], t+tx


def comparison(key, info, cert):
    band, start, stop, lo, hi = key
    isolated = len(info['H'][0]) == 4
    axis = info.get('axis', 0)
    E, rays, d, Y, _, _, D, total = raw.components(band, isolated)
    h, x, _, _, *m = Y[:10]
    U = Q(1, 2)*(var(61)+var(347))
    G, R, v = map(var, range(2, 5))
    lost = R-G-v+Q(1, 2)*(var(27)+var(313))
    yield from (G-x-v, h-G-R, G-x-R+lost-m[0], m[0]-U,
                lost+v-var(61)-var(347), v-lost, R-Q(1, 2)*v)
    long = Q(1, 20)*Y[10]
    if isolated:
        yield m[0]-Q(1, 2)*(var(42)+var(328))
        yield Q(1, 2)*(var(42)+var(328))-U
    if len(cert[0]) == 120:
        c = Q(1, 2)*(var(31)+var(317))
        a = R-lost-c
        yield v-U-a
        yield c
        yield G-x-m[0]-v+U-c
        Y.append(20*a)
        for i in range(15):
            D[i, 14] = Poly()
    E[37:39] = [d[0]-stop*h, start*h-d[0]]
    marked = [long, v-U, lost][axis]
    E.extend((lo*h-marked, marked-hi*h))
    E.extend(2*(y-z) for y, z in zip(m[1:]+[Poly()], m, strict=True))
    E.append(2*(sum(m, Poly())-x))
    Y[10+axis] -= 20*lo*h
    tx = list(map(var, range(len(Y))))
    y, t = forms(tx, key, axis)
    unshifted = tx[:14]
    unshifted[10+axis] += 20*lo*y[0]
    assert not any(any((a-b).values()) for a, b in zip(t, alg.forms(tx, key, axis)[1], strict=True))
    residuals, costs = [], []
    for j, r in enumerate(rays):
        coeff = [info['B'][i*67+j][0] for i in range(10)]
        costs_h = info['H'][j]
        if isinstance(coeff[0], tuple):
            linear = combine(tx[:10], [combine(a, unshifted) for a in coeff])
        else:
            linear = y[0]*combine(coeff, tx[:10])
        residuals.append(linear+Q(1, 20)*y[0]*combine(costs_h, unshifted[10:10+len(costs_h)]))
        delta = r[9:]+[-sum(r[9:])]
        costs.append([abs(a)+abs(b) for a, b in zip(delta[:5], delta[1:6], strict=True)]
                     +[abs(delta[5])+2*abs(delta[6]), abs(delta[6])])
    main, sub = cert
    for ij, (row, terms) in zip(powers(range(len(Y)), 2), main, strict=True):
        i, j = ij
        prices, charges = row[:len(Y)], row[len(Y):]
        amount = D[ij]
        if j < 10:
            amount += 20*lo*sum((D[s, 10+axis] for s in set(ij)), Poly())
        yield (amount-combine(prices, Y)+combine(charges, d)
               +sum((c*E[k] for k, c in terms), Poly()))
        for f, r, cost in zip(residuals, rays, costs, strict=True):
            f[ij] = (f.get(ij, 0)-sum(a*b for a, b in zip(charges, r, strict=True))
                     +sum(c*cost[k-43] for k, c in terms if k >= 43))
        total += tx[i]*tx[j]*combine(prices, y)
    assert all(all(c >= 0 for c in row.values()) for row in residuals)
    for k, w, ids in sub:
        f = prod(t[j] for j in ids) if len(ids) == 2 else combine(ids, tx)**2
        total -= w*t[k]*f
    low = min(total.get(k, 0)*Q(1, mul(k)) for k in powers(range(len(Y)), 3))
    assert low > 0, low
    print(key, 'cubic minimum', low, flush=True)


if __name__ == '__main__':
    data = alg.pp.prices()
    for key, cert in alg.read().items():
        p = data[key[0]]
        raw.verify(comparison(key, p, cert), alg.comparison(key, p, cert))
