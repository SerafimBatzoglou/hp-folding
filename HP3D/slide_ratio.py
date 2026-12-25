"""Exact certificate for the four cases in SLIDE.md. No numerical LP required."""

from collections import Counter
from fractions import Fraction as F
from math import lcm

if not __debug__:
    raise RuntimeError("Run without -O")

RATIO = F(3643, 5000)
CASES = ((0, True), (F(1, 2), True), (F(1, 2), False), (1, False))
SUPPORTS = ('ABEL', 'BEKL', 'EKLM', 'BCEM', 'CEIM', 'CEKL', 'CEIL', 'DEKL', 'DEIL')


def margins(x, case, w=0, r=0, v=0, restart=False):
    g, l = x+r+w, x+v
    p, bonus = case
    c = F(1, 2)
    mu = g+v
    j = F(7, 2)+g-7*x*mu-F(3, 2)*v+p*x*(5*mu-9*r)/2
    if bonus:
        j += 2*x*x*mu+F(3, 2)*x*x*(2*c*mu-c*c)-F(3, 2)*x*v-(6+3*c)*x*x*p*mu
    u = 5-g/2-3*(r+l)/4
    P = (726-109*g-122*r)/200
    Y = (10+g-11*r)/3 if restart else (99+11*g-176*r)/30
    qs = (4-2*r-l-5*x, 4-(35*g+36*r+36*l+247*x)/53,
          F(7, 2)+g-9*x/2+7*x*x/(2*(1+x)), (35+12*g-9*x)/12, j, j)
    rate = F(7291, 10000) if restart else RATIO
    out = [(153*(Y if i == 5 else P)+47*q)/200-rate*u for i, q in enumerate(qs)]
    out[2] *= 1+x
    return out+[-w, -v, -r]


def coefficients(x, case, restart=False):
    b = margins(x, case, restart=restart)
    def diff(*args):
        return [t-y for t, y in zip(margins(x, case, *args, restart=restart), b)]
    return list(zip(b, diff(1, 0, 0), diff(0, 1, 0), diff(0, 0, 1)))


def lower(f, a, b, g):
    return min(f, g, (18*a-9*b-5*f+2*g)/F(6), (18*b-9*a-5*g+2*f)/F(6))


def integer_row(values):
    row = [lower(*q) for q in zip(*values)]
    scale = lcm(*(v.denominator for v in row))
    return [int(v*scale) for v in row]


def det(a, b, c):
    return (a[1]*(b[2]*c[3]-b[3]*c[2])+a[2]*(b[3]*c[1]-b[1]*c[3])
            +a[3]*(b[1]*c[2]-b[2]*c[1]))


def proves(rows):
    a, b, c, d = rows
    v = [det(b, c, d), -det(a, c, d), det(a, b, d), -det(a, b, c)]
    if max(v) <= 0:
        v = [-w for w in v]
    if min(v) < 0:
        return False
    margin, *slopes = [sum(x*y for x, y in zip(v, col)) for col in zip(*rows)]
    assert not any(slopes)
    return margin > 0


def verify(case, lo, hi, stats, depth=0, restart=False):
    vals = [coefficients(((3-i)*lo+i*hi)/3, case, restart) for i in range(4)]
    rows = dict(zip('ABCDEIKLM', map(integer_row, zip(*vals))))
    for s in SUPPORTS:
        if proves([rows[k] for k in s]):
            stats[s] += 1
            stats['depth'] = max(depth, stats['depth'])
            return
    assert depth < 20, (case, lo, hi, rows)
    mid = (lo+hi)/2
    verify(case, lo, mid, stats, depth+1, restart)
    verify(case, mid, hi, stats, depth+1, restart)


def main(restart=False):
    cut = F(1, 8) if restart else F(3, 25)
    # Strip P with H' from x >= 1/3, and C or H' for mu >= 3/4.
    for x in (F(1, 3), F(1)):
        assert min(coefficients(x, CASES[0], restart)[3]) > 0
    for x in (F(0), cut, F(1, 3)):
        for i in (2, 3):
            if i == 2 and x > cut or i == 3 and x < cut:
                continue
            b, w, r, v = coefficients(x, CASES[0], restart)[i]
            if i == 2:
                b -= 47*7*x*x/400
                b, w, r, v = (t/(1+x) for t in (b, w, r, v))
            assert 0 < w <= min(r, v) and b+w*(F(3, 4)-x) > 0
    for case in CASES:
        stats = Counter()
        verify(case, F(0), F(1, 3), stats, restart=restart)
        depth = stats.pop('depth')
        print(case, 'intervals', sum(stats.values()), 'depth', depth, dict(stats))


if __name__ == '__main__':
    main()
