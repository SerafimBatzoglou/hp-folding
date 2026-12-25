"""Exact certificate for the two local strip estimates in FLANK.md."""

from fractions import Fraction as F

if not __debug__:
    raise RuntimeError('Use assertions')


CUTS = tuple(F(v, 1000) for v in (0, 60, 80, 117, 145, 184, 1000))
PROOF = (
    (40564310900, 17361907650, -2156449178, 117618795),
    (18644228957500, 929148656918, 871774282827, -50673015756),
    (745769158300, 278132038884, -388187778508, 41782716369),
    (48474995289500, 13997514279764, -19424958305388, 3073941067393),
    (43860312735700, 12334099678080, -17195960401618, 2752518277401),
    (219301563678500, 74190079732800, -27943490137361, 2631618764142),
)


def margins(row, x, g=0, r=0, dl=0):
    g, r, l = F(g), F(r), x+dl
    p = (726-109*g-122*r)/200
    y = (99+11*g-176*r)/30
    u = 5-g/2-3*(r+l)/4-(87*l-99*r-12*g)/163724
    a = 4-2*r-l-5*x
    b = 4-(35*g+36*r+36*l+247*x)/53
    c = F(7, 2)+g-9*x/2+7*x*x/(2*(1+x))
    m = (165-11*g-3770*r-22*l)/40
    z = F(7, 2)+g-9*(F(2, 25) if row == 1 else x)*(g+l-x)
    j = F(7, 2)+g-7*x*(g+l-x)-2*x*r-2*(l-x)
    h = F(29, 10)+g-7*l/10
    choices = ((a, b, z), (c, m, z), (c, m, z), (c, m, j), (c, j, j), (h, j, j))
    return [(39*(y if row >= 4 and i == 1 else p)+11*q)/50-F(7263, 10000)*u
            for i, q in enumerate(choices[row])]


def slopes(row, x):
    values = margins(row, x)
    def delta(*args):
        return [a-b for a, b in zip(margins(row, x, *args), values)]
    g, r, l = delta(1, 0, 0), delta(0, 1, 0), delta(0, 0, 1)
    w = [g[i-2]*r[i-1]-g[i-1]*r[i-2] for i in range(3)]
    return values, g, r, l, w


def verify(row, x):
    values, g, r, l, cross = slopes(row, x)
    w = [v/slopes(row, F(0))[-1][2] for v in cross]
    dot = lambda v: sum(a*b for a, b in zip(w, v))
    assert dot(g) == dot(r) == 0
    den, a, b, c = PROOF[row]
    top = 1+x if 1 <= row <= 4 else 1
    bot = x if 2 <= row <= 4 else 1
    assert den*top*dot(values) == bot*11*(a*x*x+b*x+c)
    return w+[dot(l)]


def main():
    for row, (lo, hi) in enumerate(zip(CUTS, CUTS[1:])):
        left, right = verify(row, lo), verify(row, hi)
        assert min(left+right) >= 0 and min(sum(left[:3]), sum(right[:3])) > 0
        for i in (1, 2, 3):
            v = verify(row, ((4-i)*lo+i*hi)/4)
            assert all(4*p == (4-i)*q+i*r for p, q, r in zip(v, left, right))
        den, a, b, c = PROOF[row]
        assert den > 0 and a > 0
        at = min(hi, max(lo, F(-b, 2*a)))
        assert a*at*at+b*at+c > 0
        print(row+1, 'positive at minimum', at)


if __name__ == '__main__':
    main()
