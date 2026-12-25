"""Independent rule counts and polarization replay for the mixed family.

No calls to sheet masks, term generators or polynomial expansion.
"""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import prod

from release_checks import read
from vacancy_checks import classify

if not __debug__:
    raise RuntimeError('Use assertions')


def count(gs):
    """Count the events directly using matching components in forward order."""
    h = len(gs)
    s = gs*3
    d, m, starts, t, y, _ = classify(s, 0)
    ends = {a+b-1: b for a, b in starts.items()}
    eligible = read(s, 0)[3]
    indices = range(h, 2*h)

    def number(test):
        return sum(1 for i in indices if test(i))

    result = [
        number(lambda i: i in d), number(lambda i: i in m),
        number(lambda i: i in d and i+1 in d),
        number(lambda i: i in m and i+1 in m),
        number(lambda i: i in d and s[i+1] >= 2),
        number(lambda i: i in starts),
        number(lambda i: i in starts and s[i+1] == 1),
        number(lambda i: i in t), number(lambda i: i in y),
        number(lambda i: i not in m and i-1 not in m),
        number(lambda i: i in eligible),
        number(lambda i: {i-1, i, i+1} <= d),
        number(lambda i: starts.get(i, 0) >= 2),
        number(lambda i: i in d and i-1 in d and i-2 in d),
        number(lambda i: i in m and i+1 in m and i not in t),
        number(lambda i: i in ends and i not in starts and s[i+1] == 1),
        number(lambda i: i in ends and s[i+1] >= 2),
        number(lambda i: i in m and not s[i] and i+1 not in m),
        number(lambda i: i in y and i+1 in y),
        number(lambda i: {i, i+3} <= y and {i+1, i+2} <= m),
    ]
    for n in (2, 3, 4):
        result.append(number(lambda i: starts.get(i) == n))
    for last in (True, False):
        for guarded in (False, True):
            result.append(number(lambda i: s[i] == 1 and (not last or i+1 not in m)
                                 and ((i-1 in d) == guarded)))
    for late in (False, True):
        for inner in (False, True):
            result.append(number(lambda i: {i-1, i} <= d and ((i-2 in d) == late)
                                 and ((i+1 in d) == inner)))
            probes = [0]*3
            for i in indices:
                if i-1 not in m or not s[i] or (inner and i+1 in m):
                    continue
                if late and i-2 in m:
                    continue
                if not late and i-1 not in y and i-1 not in starts:
                    continue
                if i in starts:
                    probes[2] += 1
                elif not late and i-1 in starts:
                    probes[1] += 1
                elif late or inner:
                    probes[0] += 1
            result.extend(probes)
    for n in range(2, 9):
        result.extend([
            number(lambda i: ends.get(i, 0) not in (0, 2, 4)
                   and s[i+1] == 1 and i-n+1 not in d),
            number(lambda i: ends.get(i) == n and s[i+1] == 1 and i+2 not in d),
            number(lambda i: m.isdisjoint(range(i-n, i+2))),
        ])
    return result


def vertex(body, z):
    gs = list(map(int, body))+[0]*z
    h = len(gs)
    g = sum(bool(v) for v in gs)
    r = sum(1 for i in range(h) if gs[i] and not gs[i-1])
    ell = sum(v > 1 for v in gs)
    return (h, 22*g+9*(ell+r)-4*h, *count(gs), *count(gs[::-1]))


def polynomial(v):
    """Sixteen times h^5 times the margin per H. Work entirely in integers."""
    h, linear, *both = v
    size = len(both)//2
    rows = both[:size], both[size:]
    h2, h3 = h*h, h*h*h
    total = 0
    for a, b in (rows, rows[::-1]):
        (d, m, dd, mm, dl, f, single, fresh, y, e, eligible, inner, start, third,
         more, short_end, long_end, zero, yy, four_y, two, three, four) = a[:23]
        (D, M, DD, MM, DL, F, S, T, Y, E, W, I, J, K, V, _, _, Z, YY, Y4) = b[:20]
        # Side-independent charges for one source. Each has two copies.
        price = (14*d*M+4*dl*M-9*dd*MM-(9*f+5*single)*T)*h3
        price -= 2*(f*F+single*S+single*F+(f-single)*(F-S))*(m-fresh)*h2
        # Initial lift, release and vacancy. Divide by no powers of h.
        targets = F*e+W*(h-m)
        hole = (F-S)*y
        active = f*targets+single*hole
        small = single*(targets+hole)
        price -= (9*active+5*small-2*single*hole)*h2
        price += 2*((2*active+small)*F*h+active*(2*f*M+F*m))
        # Forced vertical or diagonal credits, then ENDCAP.
        price -= (inner*(I*(more+fresh)+J*y)
                  +2*f*(K*m+(DD-K)*fresh))*h2
        price -= ((5*short_end+9*long_end)*targets+5*short_end*hole)*h2
        # Exchange, final zero, and run trades.
        last, guarded, one, after = b[23:27]
        price -= 4*inner*(last*h+guarded*(h-m))*h2
        price -= 4*long_end*(one*h+after*(h-m))*(h-D)*h
        price -= 9*dd*Z*(h-m)*h2
        price -= 5*((two*YY+four*Y4)*h+three*J*e)*h2
        # Two consecutive misses and the multi-gap transfer.
        for i in range(27, 43, 4):
            price -= 5*a[i]*(b[i+1]*h+b[i+2]*m+b[i+3]*(m-y))*h2
        for i in range(43, len(a), 3):
            price -= 5*a[i]*b[i+1]*a[i+2]*h2
        total += 2*price
        # Opposite faces are counted just once, starting on face zero.
        total -= 2*f*(M-T)*(2*f*(M-T)+F*(m-fresh))*h
        anchor, double, first = (d-f)*T, inner*V, f*Y
        total -= (2*(anchor*(anchor+double+first)+first*(anchor+double))
                  +double*(anchor+double+first))*h
        total -= 2*(anchor*((D-F)*fresh+F*y)+first*(D-F)*fresh)*h
    return linear*h**4-2*total


def audit(units):
    points = [vertex(b, z) for a, lo, hi in units for b in (a, a[::-1]) for z in (lo, hi)]
    values = {(): 0}
    n = len(points)
    for k in range(1, 6):
        for group in combinations_with_replacement(range(n), k):
            values[group] = polynomial(tuple(map(sum, zip(*(points[i] for i in group)))))
    result = {}
    for a in combinations_with_replacement(range(n), 5):
        # Fifth mixed difference. Labeled positions may specify identical vertices.
        v = values[a]
        for j in range(5):
            v += values[a[j:j+1]]-values[a[:j]+a[j+1:]]
            for i in range(j):
                v += values[a[:i]+a[i+1:j]+a[j+1:]]-values[a[i], a[j]]
        den = 16*120*prod(points[i][0] for i in a)
        assert 10000*v > den
        result[a] = Fraction(v, den)
    print('Polarization', len(result), min(result.values()), flush=True)
    return result


if __name__ == '__main__':
    from cascade import UNITS
    audit(UNITS)
