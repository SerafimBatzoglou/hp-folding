"""Second proof check using physical windows and full cubic expansion."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from random import Random

from dense_quintic_checks import var, groups
import merge_cubic as proof
from reservation_bound_checks import combine
from scan_ratio_checks import mul
import shifted_bypass
import window_sheet
from window_sheet_checks import samples


def expand():
    y, z, f, l, p, d, e, a, b, c, j, o = map(var, range(12))
    X = p+d+e+a+b+c
    h = (y+z+f+X+F(3, 2)*l)*F(16, 13)
    v = l+F(1, 8)*h
    r = z+F(1, 2)*v
    L = X+v
    g = f+L
    mu = g+v
    B, t = h-mu, mu-r
    n, m, u, w = X-p, X-p-d, d+a+b, a+c
    J = j+d
    A = F(15, 4)*h-F(3, 8)*g-F(9, 16)*(r+L)
    A += F(3, 23504)*(12*g+69*r-57*L)+F(1, 100000)*h
    planes = [f+v-r, A+F(1, 200)*(138*g+145*r-744*h),
              A+F(1, 200)*(75*g+112*r-720*h), v+j-2*a-b-c, o+u+w-v,
              v-o-d-j, m-d, r-u, r-w]
    poly = (F(7, 2)*h+g-A)*h*h-7*mu*X*h
    for N, M, U, W, P in [(n, m, u, w, p), (m, n, w, u, p+d)]:
        poly -= (P+U)*mu*h
        poly += F(9, 4)*P*((t+J)*h+B*(W-J))
        poly += F(1, 2)*t*(N*M+U*W)
        poly += (F(19, 50)*t-F(361, 5000)*h)*(N*N+F(1, 2)*N*M)
        poly += (F(153, 50)*N+U)*((h-g-v-r+J)*M+(W+o)*B)
        poly += F(5, 4)*W*(N-U)*(g-N-r)
        poly += W*((h-X)*f-(g+v)*(N-U))
    indices = list(combinations_with_replacement(range(12), 2))
    for line in proof.FILE.read_text().splitlines():
        i, k, weight = map(int, line.split())
        assert weight > 0
        key = indices[i]
        for (idx,), factor in planes[k].items():
            mon = tuple(sorted((*key, idx)))
            poly[mon] = poly.get(mon, 0)-F(mul(key)*weight, 10**10)*factor
    assert len(poly) == 364 and all(len(i) == 3 for i in poly)
    low = min(F(x, mul(i)) for i, x in poly.items())
    assert low > F(1, 10000)
    print('Independent minimum', low)


def extra():
    groups()
    for i, j in ((0, 286), (286, 0)):
        for c, ids in [(18, (26+i, 41+i, 64+j)), (8, (61+i, 66+j, 68+j)),
                       (8, (41+i, 61+i, 67+j, 68+j))]:
            assert [v for v, w in window_sheet.terms() if sorted(w) == sorted(ids)] == [c]
    print('Six additional positive terms')


def windows():
    paths = samples()
    ids = {w: i for i, w in enumerate({p[:-1] for p in paths})}
    rows = []
    for path, (flags, off) in paths.items():
        k = 8+off+3
        gs = [1]*8+[i if i != 2 else 2+(13*j+off) % 17 for j, i in enumerate(flags)]+[1]*8
        data = shifted_bypass.masks(gs)
        q = [bits for bits, shifts in data]
        # R, G, v, x and the rate of 1 are read from the input itself.
        f, arrow, _ = path[3]
        r = int(f != 0 and not path[2][0])
        v = int(f == 2 and arrow != 0)
        x = int(f == 2 and arrow == 0)
        values = []
        for a, b in (q, q[::-1]):
            n, u, m, w = a[5][k], a[37][k], b[5][k], b[37][k]
            S = r+a[3][k]-a[1][k]
            values.extend([S+m-n, S+n-m, S+v-u-w, m+u-n, r-u,
                           a[15][k]+a[16][k]+w-v, a[40][k]+S-u])
            for diff in (a[42][k]+n-u-int(f == 1), a[43][k]+u-n, a[44][k]+x-1):
                values.extend((diff, -diff))
        rows.append((ids[path[:-1]], ids[path[1:]], values))
    assert len(rows) == 10267
    for i in range(26):
        potential = [0]*len(ids)
        for _ in potential:
            old = potential.copy()
            for a, b, values in rows:
                if potential[a] > potential[b]+values[i]:
                    potential[a] = potential[b]+values[i]
            if potential == old:
                break
        assert all(potential[a] <= potential[b]+values[i] for a, b, values in rows), i
    print(len(rows)*26, 'physical window checks')


def trials():
    rng = Random(300)
    cases = [{''.join(s)+'1': 1} for k in range(6) for s in product('012', repeat=k)]
    cases.extend({''.join(rng.choices('012', k=rng.randrange(5, 30)))+'1':
                  rng.randrange(1, 500) for _ in range(3)} for _ in range(180))
    cases.extend([{'0': 1}, {'2': 1}, {'120221': 1}, {'122021': 1},
                  {'02222220': 1, '0': 9}, {'22022': 300, '0': 1000}])
    cases.extend([{'002'+'1'*i+'22'+'0'*(11-i): 1} for i in range(1, 11)])
    cases.extend([{'002'+'1'*i+'222'+'0'*(10-i): 1} for i in range(2, 10)])
    eligible = different = both = 0
    for mix in cases:
        z = combine(mix)
        h, x, g, r, v = z[:5]
        q = proof.point(z)
        A = proof.dense_quintic.target(h, g, r, x+v)
        assert min(proof.slacks(z)) >= 0
        assert proof.unpack(q)[:5] == (h, g, r, v, x)
        E = proof.forms(q)
        assert min(E[:1]+E[3:]) >= 0
        different += z[29] != z[315]
        if 8*v >= h:
            assert min(q) >= 0
            if 1000*x <= 146*h:
                eligible += 1
                assert proof.value(q) <= (h*window_sheet.score(z)-A)*h**2
            if min(E) >= 0:
                assert 1000*(x+v) < 271*h and proof.value(q) > 0
                both += 1
    assert eligible > 100 and different > 5 and both >= 10
    print(len(cases), 'tests,', different, 'unequal runs,', eligible, 'cubic comparisons,',
          both, 'meet both affine shortfalls')


if __name__ == '__main__':
    extra()
    expand()
    trials()
    windows()
