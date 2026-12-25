"""Rational proof of the local comparison in SHORTCUT.md. Standard library only."""

from fractions import Fraction as F
from pathlib import Path

CERT = Path(__file__).with_name('shortcut_dual.txt')
SCALE = 10**10
AXES = 'xmrvp'

if not __debug__:
    raise RuntimeError('Use assertions')


class Form(tuple):
    """Constant, then the 15 linear coefficients."""
    def __add__(self, other):
        return Form(a+b for a, b in zip(self, other))

    def __sub__(self, other):
        return Form(a-b for a, b in zip(self, other))

    def __mul__(self, scalar):
        return Form(a*scalar for a in self)

    __rmul__ = __mul__

    def __neg__(self):
        return self*(-1)

    def __truediv__(self, scalar):
        return self*F(1, scalar)


BASIS = [Form(F(i == j) for j in range(16)) for i in range(16)]


def tighten(bounds):
    """Two passes of consequences of x <= G-R, x+v <= G, p <= x, R <= 1-G."""
    l, h = map(list, zip(*bounds))
    for _ in range(2):
        h[0] = min(h[0], h[1]-l[2]-l[3], h[1]-2*l[3])
        l[0] = max(l[0], l[4])
        l[1] = max(l[1], l[0]+l[2]+l[3], l[0]+2*l[3])
        h[2] = min(h[2], h[1]-l[0]-l[3], 1-l[1]+h[3])
        h[3] = min(h[3], h[1]-l[0]-l[2], (h[1]-l[0])/2)
        h[4] = min(h[4], h[0])
    assert all(a <= b for a, b in zip(l, h))
    return list(zip(l, h))


def rows(bounds):
    lo, hi = zip(*bounds)
    e, x, m, r, v, p, Z, P, V, W, D, F1, C, H, S, Q = BASIS
    g, l = m-v, x+v
    table = [g-r-x, g-l, x-p, e-g-r]

    for i, j, product in ((0, 1, Z), (4, 1, P), (3, 1, V), (4, 2, W)):
        for k, t, sign in ((lo, lo, 1), (hi, hi, 1), (lo, hi, -1), (hi, lo, -1)):
            a, b = k[i], t[j]
            diff = product-a*BASIS[j+1]-b*BASIS[i+1]+a*b*e
            table.append(sign*diff)

    mid = (hi[0]+lo[0])/2
    for var, y in ((D, P), (F1, 2*P+V)):
        table.extend((var-2*mid*Z+mid*mid*m+2*hi[0]*y, var-lo[0]*(Z-2*y)))
    for c in (F(1, 20), F(1, 10), F(1, 8), F(3, 20), F(1, 5)):
        table.append(C-2*c*(Z-P)+c*c*e)
    table.extend((H-max(0, lo[0]-2*hi[4]-hi[3])*(r-v),
                  H-max(0, lo[2]-hi[3])*(x-2*p-v),
                  H-lo[0]*r+2*W+(hi[0]+hi[2])*v))

    table.extend((S-(726*e-109*g-122*r)/200, S-(49*e+6*g-45*r)/15,
                  S-(10*e+g-11*r)/3, Q-(35*e+12*g-9*x)/12))
    a, b = F(43, 100), F(11, 200)
    col = g+r+(l+x)/2
    u = F(1, 2)-2*a*a-a*b-7*b*b/2
    assert 4*a+b-2+u/2 < 0
    tangent = (4*a+b-2)*col+(a+7*b)*x+u*(e+x+col)/2
    y = 4*e+g-6*x-v/2+tangent
    table.extend((Q-y+g+2*r, Q-y+2*g-x))
    table.append(Q-(7*e/2+g-7*Z-2*V+5*P/2-9*W/2+D+F1+3*C/2+3*H))
    assert len(table) == 39
    target = (19*S+6*Q)/25-F(7301, 10000)*(5*e-g/2-3*(r+l)/4)
    return table, target


def children(box, i):
    a, b = box[i]
    assert a < b
    for interval in (((a+b)/2, b), (a, (a+b)/2)):
        yield box[:i]+[interval]+box[i+1:]


def check():
    lines = iter(CERT.read_text().splitlines())
    stack = [([(F(0), F(1))]*5, 0)]
    leaves = depth = terms = 0
    lower = F(1)
    while stack:
        box, d = stack.pop()
        box = tighten(box)
        line = next(lines)
        if len(line) == 1 and line in AXES:
            stack.extend((sub, d+1) for sub in children(box, AXES.index(line)))
            continue
        assert line.startswith('! ')
        leaves += 1
        depth = max(depth, d)
        table, target = rows(box)
        rest = SCALE*target
        for pair in line.split()[1:]:
            i, coeff = map(int, pair.split(':'))
            assert 0 <= i < len(table) and coeff > 0
            rest -= coeff*table[i]
            terms += 1
        limits = box+[(0, 1)]*8+[(0, 10)]*2
        left = rest[0]+sum(min(a*c, b*c) for (a, b), c in zip(limits, rest[1:]))
        assert left > 0
        lower = min(lower, left/SCALE)
    assert next(lines, None) is None
    print(leaves, 'boxes, depth', depth, 'terms', terms, 'slack >=', lower)
    return lower


if __name__ == '__main__':
    check()
