"""Rebuild the shifted cubic by multiplication and verify supports on physical windows."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import lcm
from random import Random

import core_band
from dense_quintic_checks import var, Poly
from merge_cubic_checks import extra
from scan_ratio_checks import mul
import shifted_bypass
import slot_cubic as alg
import window_sheet
from window_sheet_checks import samples

if not __debug__:
    raise RuntimeError('Enable assertions')

PAIRS = list(combinations_with_replacement(range(12), 2))
LOCAL = (27, 29, 31, 39, 40, 42, 61, 64)
TAIL = (120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 134, 136, 137, 138,
        147, 148, 149, 150, 151, 152, 153, 154, 158, 159, 160, 161, 162, 163, 164, 165, 173)
COMMON = (*range(9), 23, 300, 301)


def retained():
    extra()
    terms = {tuple(sorted(t)): c for c, t in window_sheet.terms()}
    seen = set()
    for i, j in ((0, 286), (286, 0)):
        for k, raw in enumerate([[134], [136, 137, 138, 173], [147, 148, 149, 150],
                                [151, 152, 153, 154], [158, 159, 160, 161], [162, 163, 164, 165]]):
            for b in raw:
                factor = (25+j,) if b in (138, 148, 149, 150, 152, 153, 154, 159, 160, 161,
                                           163, 164, 165) else ()
                ids = tuple(sorted((120+i+k%2, b+i, 122+j+k%2, 124+j+k, *factor)))
                assert ids not in seen
                seen.add(ids)
                assert terms[ids] == (4 if k > 3 else 6 if b in (134, 137, 138) else 12), ids
    assert len(seen) == 42
    print('42 distinct additional slot terms')


def price(h, x, g, r, v):
    return (Q(375001, 100000)*h-Q(3, 8)*g-Q(9, 16)*(x+r+v)
            +Q(3, 23504)*(12*g+69*r-57*(x+v)))


def combine(a, b):
    return sum((i*j for i, j in zip(a, b, strict=True) if i), Poly())


def expansion(lo, hi, table):
    q = list(map(var, range(12)))
    y, z, f, l, p, d, e, a, b, c, S, T = q
    m, u, w = e+a+b+c, d+a+b, a+c
    n = m+d
    x = n+p
    h = (y+z+f+x+Q(3, 2)*l)*Q(20, 17)
    v = l+Q(1, 10)*h
    g, r = f+x+v, z+Q(1, 2)*v
    A = price(h, x, g, r, v)
    t, B = g+v-r, h-g-v
    fs = [h, x, g, r, v, n, m, u, w, S, T]
    forms = q+[h, B, g-x-r, m-d, r-u, r-w, v-u, v-w,
               A-Q(1, 200)*(744*h-138*g-145*r), A-Q(1, 200)*(720*h-75*g-112*r),
               A-Q(149, 50)*h-g+Q(6, 5)*x, A-Q(35, 12)*h-g+Q(3, 4)*x,
               g-lo*h, hi*h-g, Q(1, 8)*h-v, r-S, r-T, v+S-u-w, v+T-u-w, v-S, v-T]
    # Treat flow coordinates as independent variables after the first twelve.
    H, X, G, R, V = [var(12+k) for k in range(5)]
    lookup = lambda k: var(12+k)
    S0, S1 = R-G-V+lookup(27), R-G-V+lookup(313)
    features = [H, X, G, R, V, lookup(29), lookup(315), lookup(61), lookup(347), S0, S1]
    short = price(H, X, G, R, V)
    prices = []
    for k in range(780):
        unit = [0]*780
        unit[k] = 1
        offers = list(core_band.affine(unit))
        if k not in COMMON:
            assert not any(offers)
        else:
            prices.append([value*lookup(k) for value in offers])
    bounds = [sum(col, Poly())-short for col in zip(*prices, strict=True)]
    bounds.extend((V-Q(1, 8)*H, Q(1, 10)*H-V, (lo+Q(1, 10))*H-G-V, lo*H-G, G-hi*H))
    D = h*h*(Q(7, 2)*h+g-A)-7*x*(g+v)*h
    K = Q(7, 2)-Q(3, 2)*Q(171, 1000)*(Q(9, 8)+hi)
    slope = lo+Q(1, 10)
    L = Q(4, 5)*(h-g-r-r)-Q(4, 25)*h-Q(69, 160)*v
    for i, j, N, M, U, W, P, s, ss in [(0, 286, n, m, u, w, p, S0, S1),
                                       (286, 0, m, n, w, u, p+d, S1, S0)]:
        first = N-lookup(i+42)
        D += Q(9, 4)*(P*(h*(t+ss)+B*lookup(j+64))+N*h*lookup(j+31))
        D -= h*(P+U)*(g+v)
        D += Q(1, 2)*t*((N+first)*M+U*W)
        D += (Q(19, 50)*t-Q(361, 5000)*h)*(N*N+Q(1, 2)*N*M)
        D += (K*N+U)*(M*(B-r+s)+B*(lookup(j+39)+lookup(j+40)))
        D += (g-r-N)*(Q(5, 4)*(N-U)*lookup(j+42)+Q(6, 5)*W*first)
        D += W*(f*(h-x)-(g+v)*(N-U))
        D += L*(Q(3, 4)*(x-M)*(v+P+N*slope)+Q(3, 2)*W*(v+P+2*slope*N)
                +Q(1, 2)*(M-W)*(v+slope*P))
    parts = {k: Poly() for k in PAIRS}
    free = Poly()
    for key, val in D.items():
        assert len(key) == 3 and key[1] < 12
        if key[-1] < 12:
            free[key] = val
        else:
            parts[key[:2]][(key[2],)] = val
    rows, linear, squares = table
    assertions = []
    for (i, j), (y0, use) in zip(PAIRS, rows, strict=True):
        free += q[i]*q[j]*combine(y0, fs)
        row = parts[i, j]-combine(y0, features)+sum((val*bounds[k] for k, val in use), Poly())
        assertions.append({idx-12: val for (idx,), val in row.items() if val})
    for k, j, val in linear:
        i, l = PAIRS[k]
        free -= q[i]*q[l]*forms[j]*val
    for j, val, v0 in squares:
        free -= combine(v0, q)**2*forms[j]*val
    assert len(free) == 364 and all(len(k) == 3 for k in free)
    low = min(Q(v0, mul(k)) for k, v0 in free.items())
    assert low > Q(1, 10000)
    print('Independent minimum', lo, low, flush=True)
    return assertions


def physical(columns=LOCAL+TAIL):
    paths = samples()
    ids = {w: k for k, w in enumerate({p[:-1] for p in paths})}
    words = {}
    arcs = []
    for path, (seq, off) in paths.items():
        vals = [0]*780
        gs = [1]*8+[c if c != 2 else 2+(17*i+off) % 97 for i, c in enumerate(seq)]+[1]*8
        for k, (bits, _) in enumerate(shifted_bypass.masks(gs)):
            for j in columns:
                bit = j-24 if j < 310 else j-310
                reach = window_sheet.span(bit)[1]
                # Slide each mask separately to put its full dependency in the word.
                at = 8+off+(reach if k else 6-reach)
                vals[j+(286 if j < 310 else 92)*k] = bits[bit][at]
        pos = tuple(int(p[0] > 0) for p in path)
        x, link, _ = path[-1]
        r, y = int(pos[-2:] == (0, 1)), int(pos[-3:] == (1, 0, 1))
        vals[:8] = [1, int(x == 2 and not link), pos[-1], r, int(x == 2 and bool(link)),
                    int(all(pos[-3:])), int(all(pos[-4:])), y]
        vals[23] = int(pos[-5:] == (1, 1, 0, 1, 1))
        vals[300] = int(pos[-5:] == (1, 1, 1, 1, 0))
        vals[301] = int(pos[-4:] == (0, 0, 0, 1))
        for last_long in (0, 1):
            vals[8] = y*last_long
            following = int(not y) if r else last_long
            i = words.setdefault(bytes(vals), len(words))
            arcs.append((2*ids[path[:-1]]+last_long, 2*ids[path[1:]]+following, i))
    assert len(arcs) == 20534
    return list(words), arcs, 2*len(ids)


def local(z):
    x, v = z[1], z[4]
    for i in (0, 286):
        n, u = z[i+29], z[i+61]
        a = z[i+120:i+174]
        yield from (a[14]-x-v, a[17]+2*(a[16]+a[53])+n-x-v, a[18]-n,
                    a[0]-z[0]+z[2]+2*z[3]+v, a[2]-z[0]+z[2]+2*z[3],
                    a[1]-a[0], a[3]-a[2], a[27]+n-x-v, a[31]+n-x-v,
                    sum(a[28:31])-2*n, sum(a[32:35])-2*n, a[38]-v, a[42]-v,
                    sum(a[39:42])+n-x, sum(a[43:46])+n-x)
        for val in (a[4]+a[5]+n-x, a[6]+a[7]-u, a[8]+a[9]+u-n):
            yield val
            yield -val


def trials():
    from scan_price_checks import counts
    periods = ['2', '00000002', '0012222221', '00101', '00201']
    cases = [(58766, 101436, 11850, 2185, 64), (87775, 56405, 12732, 21639, 45095),
             (104347, 16021, 10175, 47668, 85479)]
    rng = Random(301)
    for i, weights in enumerate(cases):
        lo, hi = alg.EDGES[i:i+2]
        z0 = [10*a for a in counts(dict(zip(periods, weights)))]
        for j in range(51):
            z = list(z0)
            if j:
                word = ''.join(rng.choices('012', k=12))+'1'
                other = counts({word: 1, '120221' if j % 2 else '122021': 3})
                z = [a+j*b for a, b in zip(z, other)]
            h, x, g, r, v = z[:5]
            assert lo*h <= g <= hi*h and h <= 10*v and 8*v <= h
            assert max(alg.bounds(z, lo, hi)) <= 0
            q = alg.point(z)
            original = window_sheet.score(z)
            if alg.feature(q) != alg.actual(z):
                for k in LOCAL:
                    z[k], z[k+286] = z[k+286], z[k]
            assert alg.feature(q) == alg.actual(z)
            assert min(alg.forms(q, lo, hi)) >= 0
            lower = alg.cubic(q, lo, hi)+alg.auxiliary(q, z, hi)
            assert 0 < lower <= (h*original-price(h, x, g, r, v))*h**2
        print(lo, '51 mixtures with all affine offers at or below target')


def verify_graph(assertions):
    words, arcs, size = physical()
    def check(weights):
        potential = [0]*size
        for _ in range(size):
            stable = True
            for a, b, i in arcs:
                d = potential[b]+weights[i]
                if d < potential[a]:
                    potential[a] = d
                    stable = False
            if stable:
                break
        assert all(potential[b]+weights[i] >= potential[a] for a, b, i in arcs)
    for col in zip(*(local(row) for row in words), strict=True):
        check(col)
    for j, expr in enumerate(assertions):
        scale = lcm(*(a.denominator for a in expr.values()))
        for flip in (0, 1):
            def change(i):
                if not flip or i in COMMON:
                    return i
                if i in LOCAL:
                    return i+286
                assert i-286 in LOCAL
                return i-286
            terms = [(change(i), int(v*scale)) for i, v in expr.items()]
            check([sum(c*z[k] for k, c in terms) for z in words])
    print('Independent arcs checked', (42+2*len(assertions))*len(arcs))


if __name__ == '__main__':
    retained()
    tables = alg.read()
    constraints = []
    for a, b in zip(alg.EDGES, alg.EDGES[1:]):
        constraints.extend(expansion(a, b, tables[a]))
    trials()
    verify_graph(constraints)
