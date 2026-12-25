"""Six quintics certifying a necessary restriction on the match rate."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement as powers, product
from math import prod, comb
from pathlib import Path

import dense_quintic as dense
import fourth_run_profile

if not __debug__:
    raise RuntimeError('Enable assertions')

FILE = Path(__file__).with_name('scan_ratio_weights.txt')
CUT = F(141, 1000)
CASES = [(i, j, both) for i, j in ((0, 0), (1, 0), (1, 1)) for both in (True, False)]


def slacks(z):
    h, x, g, r, v, t, w = z[:7]
    a, b = 2*r+t-g, g-r-2*t+w
    yield from (g-r-x, 2*r-a-v, r-a-b-z[300])
    for off in (0, 286):
        n = z[29+off]
        m, j = z[315-off], z[338-off]
        yield m+j-n
        yield z[39+off]-z[61+off]


def local():
    edges = fourth_run_profile.graph()
    columns = [tuple(slacks(z)) for _, _, z in edges]
    for k, values in enumerate(zip(*columns, strict=True)):
        p = [0]*784
        costs = [(a, b, c) for (a, b, _), c in zip(edges, values)]
        for _ in p:
            before = p.copy()
            for a, b, c in costs:
                p[b] = min(p[b], p[a]+c)
            if before == p:
                break
        assert all(p[a]+c >= p[b] for a, b, c in costs), k
    print(len(columns)*len(columns[0]), 'arc checks')


def unpack(q):
    b, z, f, y, d, l = q
    x = l+2*d
    h = (b+z+f+F(3*y, 2)+x)/(1-F(3, 2)*CUT)
    v = y+CUT*h
    r = z+v/2
    L = x+v
    return h, f+L, r, L, v, x, d


def forms(q):
    h, g, r, L, v, x, _ = unpack(q)
    a = dense.target(h, g, r, L)
    p = 720*h-45*g-405*r
    t = 720*h-75*g-16*r-443*(2*r-v)
    return (h-g-v, g-r-x, a-(744*h-138*g-145*r)/200, a-(720*h-75*g-112*r)/200,
            a-(149*h+50*g-60*x)/50, a-(56*p+167*t)/(223*200))


def lower(h, g, r, L, v, x, n, m, u, w):
    """Homogeneous lower difference, on totals."""
    mu = g+v
    t, B, e = mu-r, h-mu, h-mu-r
    k = F(7*h*h-3*x*(h+mu), 2)
    ans = (F(7*h, 2)+g-dense.target(h, g, r, L))*h**4-9*mu*x*h**3
    ans += t*(n*m+u*w)*h*h+F(3, 2)*t*t*n*m*h
    for a, b, i, j in [(n, m, u, w), (m, n, w, u)]:
        ans += (mu*(a-i)+F(9, 4)*t*(x-a))*h**3
        ans += (e*b+B*j)*(k*a+i*h*h)
    return ans


@cache
def sample(key):
    h, g, r, L, v, x, d = unpack([key.count(i) for i in range(6)])
    out = []
    for i, j, both in CASES:
        n, m = (x, x) if both else (2*d, d)
        out.append(lower(h, g, r, L, v, x, n, m, i*n, j*m))
    return tuple(out)


def coefficients(beta):
    counts = sorted(Counter(beta).items())
    ans = [0]*6
    for sub in product(*(range(n+1) for _, n in counts)):
        key = tuple(i for (i, _), k in zip(counts, sub) for _ in range(k))
        mult = prod(comb(n, k) for (_, n), k in zip(counts, sub))
        for j, value in enumerate(sample(key)):
            ans[j] += (-1)**(5-len(key))*mult*value
    return [a/120 for a in ans]


def verify():
    costs = {k: coefficients(k) for k in powers(range(6), 5)}
    rows = list(powers(range(6), 4))
    cols = [forms([int(i == j) for j in range(6)]) for i in range(6)]
    seen = set()
    for line in FILE.read_text().splitlines():
        case, a, b, weight = map(int, line.split())
        assert 0 <= case < 6 and 0 <= a < len(rows) and 0 <= b < 6 and weight > 0
        assert (case, a, b) not in seen
        seen.add((case, a, b))
        for i, column in enumerate(cols):
            beta = tuple(sorted((*rows[a], i)))
            costs[beta][case] -= F(weight*beta.count(i), 5*10**10)*column[b]
    minima = [min(col) for col in zip(*costs.values(), strict=True)]
    assert min(minima) > F(1, 1000)
    print(len(seen), 'weights,', 6*len(costs), 'coefficients, minimum', min(minima))
    print('Case minima', *(float(x) for x in minima))


if __name__ == '__main__':
    local()
    verify()
