"""Check the two-scan cubic by direct expansion and the uncompressed physical graph."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import lcm, prod
from random import Random

import core_band
from dense_quintic_checks import Poly, var
from long_cubic_checks import EXAMPLES, counts, part
from merge_cubic_checks import extra
import paired_cubic as alg
from scan_ratio_checks import mul
from slot_cubic_checks import COMMON, combine, physical, price
import window_sheet

if not __debug__:
    raise RuntimeError('Enable assertions')

LOCAL = (27, 29, 31, 36, 39, 40, 42, 52, 56, 57, 61, 62, 63, 64, 65, 71, 72, 73,
         75, 76, 77, 78, 79, 80, 82, 83, 85, *range(130, 182))


def retained():
    extra()
    common, near = part()
    terms = {tuple(sorted(ids)): c for c, ids in window_sheet.terms()}
    for i, j in [(0, 286), (286, 0)]:
        for src, more, dest in [(71, (), 77), (71, (25,), 78), (71, (86,), 79),
                                (72, (86,), 82), (73, (), 83), (73, (86,), 85),
                                (36, (33,), 52)]:
            ids = tuple(sorted([i+src, *(i+k for k in more), j+dest]))
            assert ids not in common and terms[ids] == 10
            common[ids] = 10
    included = common | near
    assert len(included) == 244 and all(v > 0 for k, v in terms.items() if k not in included)
    print(len(included), 'products including', len(near), 'slots')
    return included, near


def expansion(band, table, near, *, cut=None, starts=False, clearance=False,
              parent=None, replacement=None, variables=None, exception_minimum=None):
    lo, hi = band
    four = cut is not None
    tau, cap = (cut, Q(3, 40)) if four else (Q(3, 40), Q(1, 10))
    assert four or not starts
    assert starts or not clearance
    if clearance:
        assert len(near) == 132
        cap = Q(1, 20)
    dim = 20 if starts else 18
    pairs = list(combinations_with_replacement(range(dim), 2))
    q = [var(i) for i in range(dim)]
    if variables is not None:
        q, dim = variables
        assert len(q) == 20 and clearance and replacement is not None
    def row(a):
        s, b, c, t, d, y, S = q[a:a+7]
        if four:
            t = t+d-c
        n = s+b+c+t
        return n, b+c, c+t, b+c+t, d, S, y, c+t+d+y
    left, right = row(4), row(11)
    n, u, j, I, d, S, y, p = left
    m, w, k, J, e, T, yy, pp = right
    delta = n+p-m-pp
    x = (n+p+m+pp)*Q(1, 2)
    h = (q[0]+q[1]+q[2]+Q(3, 2)*q[3]+x)*(1/(1-Q(3, 2)*tau))
    v = q[3]+tau*h
    g = q[2]+x+v
    r = q[1]+Q(1, 2)*v
    fs = [h, x, g, r, v, *left[:6], *right[:6]]
    A = price(h, x, g, r, v)
    mu = g+v
    B, t = h-mu, mu-r
    forms = [B, g-x-r, 2*m-n, 2*n-m, r-u, r-w, v-u, v-w,
             A-Q(1, 200)*(744*h-138*g-145*r), A-Q(18, 5)*h+Q(3, 8)*g+Q(14, 25)*r,
             A-Q(149, 50)*h-g+Q(6, 5)*x, A-Q(35, 12)*h-g+Q(3, 4)*x,
             g-lo*h, hi*h-g, cap*h-v, r-S, r-T, S+v-u-w, T+v-u-w, v-S, v-T,
             j-d, k-e, *q, delta]
    if four:
        forms[21:23] = [
            I-u, J-w, S+n-m, T+n-m, S+m-n, T+m-n, u+m-n, w+n-m,
            q[2]+u-n, q[2]+w-m, v+w-u+n-m, v+u-w+m-n,
            A-Q(543, 128)*(h-g)-Q(347, 256)*r,
            A-Q(8877, 2000)*h+Q(827, 200)*g+Q(427, 200)*r,
            A-Q(1, 60)*(205*h+9*g-157*r), A-Q(1, 15)*(49*h+6*g-37*r),
            A-Q(1, 96)*(311*h+41*g-216*r)]
    if starts:
        fs.extend(q[18:])
        forms[38:38] = [r-S-q[18], r-T-q[19], v-r+S+q[18]-u, v-r+T+q[19]-w]
    if clearance:
        forms[42:42] = [g-r+S-x-n, g-r+T-x-m]
    def z(k):
        return var(dim+k)
    H, X, G, R, V = map(z, range(5))
    features = [H, X, G, R, V]
    for i in (0, 286):
        features.extend([z(i+l) for l in (29, 61, 52, 42, 71)]+[R-G-V+z(i+27)])
    if starts:
        features.extend((z(31), z(317)))
    target = price(H, X, G, R, V)
    prices = []
    for i in range(780):
        bits = [0]*780
        bits[i] = 1
        weights = list(core_band.affine(bits))
        if i in COMMON:
            prices.append([c*z(i) for c in weights])
        else:
            assert not any(weights)
    bounds = [sum(col, Poly())-target for col in zip(*prices, strict=True)]
    bounds.extend([V-cap*H, tau*H-V, lo*H-G, G-hi*H])
    if exception_minimum is not None:
        assert clearance and replacement is None and tau == 0 and exception_minimum > 0
        # Independent homogeneous version of Stats.mix and the reversed offer 32.
        def mix(h, g, r):
            return Q(1, 100000)*(443707*h-414674*(g+r)+207191*r)
        forms[35:38] = [A-mix(h, g, r), Q(15, 4)*h-Q(3, 8)*g-Q(9, 16)*(r+x+v)
                        +Q(14, 5)*(Q(51, 1000)*h-x)-A, x]
        bounds[31:33] = [mix(H, G, R)-target, -bounds[31]]
    if replacement is not None:
        # The domain constraints above use the actual subinterval.
        # The sheet lower estimate uses the enclosing interval throughout.
        assert clearance and parent[0] <= lo < hi <= parent[1]
        lo, hi = parent
    K = Q(7, 2)-Q(147, 500)*(Q(11, 10)+hi)
    D = (Q(7, 2)*h+g-A)*h*h-7*mu*x*h
    D += (Q(19, 50)*t-Q(361, 5000)*h)*(n*n+n*m+m*m)
    replacements = {}
    original_pairs = {}
    exact_counts = {}
    for off, rev, a, b in [(0, 286, left, right), (286, 0, right, left)]:
        N, U, b2, W, b3, loss, tail, P = a
        M, U2, k2, W2, k3, loss2, tail2, P2 = b
        s, ell = N-W, b3+tail
        def f(i):
            return z(i+off)
        def o(i):
            return z(i+rev)
        C, C2 = f(31), o(31)
        Y, occupied = G-C-f(29), G+V-C
        if starts:
            C, C2 = (q[19], q[18]) if off else (q[18], q[19])
            Y, occupied = g-C-N, mu-C
        D -= mu*(P+U)*h
        D += Q(9, 4)*P*(h*(t+loss2)+B*o(64))+Q(1, 4)*(9*N+5*s)*h*C2
        D += Q(1, 2)*(occupied if four else t)*((2*N-W)*M+s*(M-W2)+W*W2)
        if four:
            D += Q(5, 4)*h*f(44)*tail2
            D += ((B-r+loss)*M+B*(o(39)+o(40)))*(Q(7, 2)*N+U)
            D -= (M+o(39)+o(40))*((1-lo-tau)*(N+Q(1, 2)*s)*M+Q(1, 8)*N*(2*N+M))
            D += Y*W2*(3*s+Q(5, 4)*(W-U))
            D -= Q(1, 2)*hi*s*W2*(3*M+(hi+cap)*(2*N+M))
        else:
            D += ((B-r+loss)*M+B*(o(39)+o(40)))*(K*N+U)
            D += Y*W2*((K-Q(1, 2))*s+Q(5, 4)*(W-U))
        D += Q(1, 2)*M*(mu*ell+C2*b2)
        D += U2*((h-x)*q[2]-mu*(N-U))
        D += ell*(h*o(62)+B*o(63)+Q(1, 4)*((k3+tail2)*f(56)+k2*Y))
        tangent = Q(3 if clearance else 8, 25)
        if replacement is not None:
            tangent = max(tangent, lo-Q(9, 100))
            D += replacement(parent, off, z, fs, a, b, C, C2)
        D += Q(1, 8)*ell*ell*(2*tangent*o(57)-tangent**2*H)
        D += Q(5, 4)*((b2-b3)*(h*o(65)+mu*o(75))+b3*(h*(o(77)+o(80))+mu*o(78))
                      +tail*h*o(83)+f(36)*(B-r+loss)*k2)
        rate = N+r-loss+U if four else v+N
        D += Q(5, 4)*rate*((b2-b3)*o(76)+b3*(o(79)+o(82))+tail*o(85))
        # Substitute in the original products without the grouped slot formula.
        replacements[off+25] = lo+tau
        replacements[off+41] = 1-cap-hi
        for j0 in (0, 1):
            a0 = Q(43+10*j0, 100)
            replacements[off+120+j0] = (a0*(2*(h-g-(2-j0)*r)-v+loss)
                                          -a0*a0*h-Q(1, 40)*(v-loss))
            if four:
                theta = Q(725 if lo < Q(27, 100) else 540 if lo < Q(2, 5) else 380, 1000)
                theta += Q(3*j0, 50)
                center = 2*(h-g)-(3-2*j0)*r+U-2*v+(1-j0)*loss
                replacements[off+120+j0] = theta*(center-theta*h)-Q(1, 400)*(50*r+17*v)
            if clearance:
                original_pairs[off+120+j0] = replacements[off+120+j0]
                ceiling = 1-lo-tau
                free_sites = B-(2-j0)*(r-loss)+C
                clear_windows = h-x-W2-(3-j0)*(M+v-U2)
                replacements[off+120+j0] = (ceiling*clear_windows
                                            +((1 if exception_minimum is not None else Q(951, 1000))-tau)
                                            *(free_sites-ceiling*h))
                gain = ((3-j0)*(V-o(39)-o(40))
                        +(2-j0)*(X+V+2*o(29)-o(61)-o(63)-o(27)))
                amount = k2 if j0 else P2-k2
                # Use the scan's own tail count. The identity P = x-N holds only
                # on the equality plane, while supports compare formal coefficients.
                source = b2+b3+tail if j0 else x
                if replacement is None:
                    D += Q(3, 4)*ceiling*amount*(source+v)*gain
            replacements[off+122+j0] = 1
        for i, val in zip((124, 125, 126, 127, 128, 129, 178, 179, 51, 67),
                          (ell, b2, U+b2-W, W-b2, W-U, s, W-b2, U+b2-W, ell, f(29)-f(61))):
            replacements[off+i] = val
        if clearance:
            for mask, expr in ((29, N), (31, C), (170, W), (171, s), (174, r-loss),
                               (175, mu+r-loss), (176, v+r-loss+N+C), (177, r-loss+C)):
                exact_counts[off+mask] = expr
    for ids, c in near.items():
        if replacement is not None and not any(k in exact_counts for k in ids):
            continue
        values = replacements
        if clearance and any(k in exact_counts for k in ids):
            values = replacements | exact_counts
            outer = next(k for k in ids if k in original_pairs)
            j0 = int(outer in (121, 407))
            if 31 in ids or 317 in ids:
                values[outer] = original_pairs[outer]
            else:
                values[outer] = max(0, 1-(2-j0)*hi-2*cap)*max(0, 1-(3-j0)*hi)
        D += Q(c, 8)*prod(values.get(i, z(i)) for i in ids)
    if variables is not None:
        return D, forms, fs, bounds
    free = Poly.fromkeys(combinations_with_replacement(range(dim), 3), 0)
    parts = {k: Poly() for k in pairs}
    for key, val in D.items():
        assert len(key) == 3 and key[1] < dim, (key, val)
        if key[2] < dim:
            free[key] = val
        else:
            parts[key[:2]][(key[2],)] = val
    rows, linear, squares = table
    assertions = []
    for (i, j), (a, terms) in zip(pairs, rows, strict=True):
        free += q[i]*q[j]*combine(a, fs)
        cost = parts[i, j]-combine(a, features)+sum((v0*bounds[k0] for k0, v0 in terms), Poly())
        assertions.append({idx-dim: val for (idx,), val in cost.items() if val})
    swap = [*range(4), *range(11, 18), *range(4, 11)]
    if starts:
        swap += [19, 18]
    def mirror(key):
        return tuple(sorted(swap[i] for i in key))
    assert len(free) == (1540 if starts else 1140)
    assert all(free[mirror(key)] == v0 for key, v0 in free.items())
    sub = Poly()
    for k0, j0, val in linear:
        if isinstance(k0, tuple):
            assert val >= 0 and all(0 <= a < len(forms)-1 for a in (*k0, j0))
            sub += val*forms[k0[0]]*forms[k0[1]]*forms[j0]
            continue
        i0, l0 = pairs[k0]
        sub += val*q[i0]*q[l0]*forms[j0]
    for j0, val, vec in squares:
        sub += val*combine(vec, q)**2*forms[j0]
    low = min((v0-(sub.get(key, 0)+sub.get(mirror(key), 0))*Q(1, 2))*Q(1, mul(key))
              for key, v0 in free.items())
    print('Independent minimum', band, low, flush=True)
    if exception_minimum is not None:
        assert low == exception_minimum
    else:
        assert low > Q(1, 10000)
    return assertions


def trials(included):
    rng = Random(303)
    tested = 0
    for band, mix in zip(alg.BANDS, EXAMPLES, strict=True):
        start = counts(mix)
        for j in range(101):
            z = start
            if j:
                w = counts({''.join(rng.choices('012', k=16))+'1': 1, '122021': 2})
                z = [a+j*b for a, b in zip(start, w)]
            if max(alg.conditions(z, band)) > 0:
                continue
            h, x, g, r, v = z[:5]
            q = alg.point(z)
            assert min(q) >= 0 and alg.forms(q, band)[-1] == 0
            assert min(alg.forms(q, band)) >= 0
            assert alg.feature(q) == (*z[:5], *alg.observed(z, 0), *alg.observed(z, 286))
            lower = (alg.pure(q, band)+alg.auxiliary(q, z, band))/h**3
            exact = Q(7, 2)+Q(g, h)-price(h, x, g, r, v)/h
            vals = [Q(i, h) for i in z]
            exact += sum(Q(c, 8)*prod(vals[k] for k in ids) for ids, c in included.items())
            assert 0 < lower <= exact <= window_sheet.score(z)-price(h, x, g, r, v)/h
            tested += 1
    assert tested >= 3
    print(tested, 'physical mixtures', flush=True)


def verify_graph(assertions, *, four=False, starts=False, clearance=False, extra=()):
    local = (LOCAL+(44, 69, 86, 120, 121) if four else LOCAL)+extra
    words, arcs, size = physical(local)
    def check(weights):
        p = [0]*size
        for _ in range(size):
            stable = True
            for a, b, i in arcs:
                if p[a] > p[b]+weights[i]:
                    p[a] = p[b]+weights[i]
                    stable = False
            if stable:
                break
        assert all(p[a] <= p[b]+weights[i] for a, b, i in arcs)
    for i in (0, 286):
        if clearance:
            check([z[i+27]-z[1]-z[4]-z[i+29] for z in words])
        if starts:
            check([z[2]+z[4]-z[i+27]-z[i+31] for z in words])
            check([z[i+31]+z[i+27]-z[2]-z[i+61] for z in words])
        if four:
            def costs(z):
                n, u = z[i+29], z[i+61]
                m, w = z[286-i+29], z[286-i+61]
                group = z[2]+z[4]-z[i+27]
                return (z[i+69]-z[i+73], z[i+86]-n-u-group,
                        z[i+120]+z[2]+2*z[4]-z[0]-u+group,
                        z[i+121]+z[2]+2*z[4]-z[0]-u, z[4]+n-m-u+w)
            for col in zip(*(costs(z) for z in words), strict=True):
                check(col)
        check([z[i+52]-z[i+71] for z in words])
        for sign in (1, -1):
            check([sign*(z[i+71]-z[i+72]) for z in words])
            check([sign*(z[i+29]+z[i+52]+z[i+71]+z[i+73]-z[1]) for z in words])
    for expr in assertions:
        den = lcm(*(v.denominator for v in expr.values()))
        available = {k+(286 if k < 310 else 92) for k in local}
        assert all(i in COMMON or i in local or i in available for i in expr)
        terms = [(i, int(v*den)) for i, v in expr.items()]
        check([sum(c*z[i] for i, c in terms) for z in words])
    print(len(arcs)*(10+10*int(four)+4*int(starts)+2*int(clearance)+len(assertions)), 'physical arc tests')


if __name__ == '__main__':
    included, near = retained()
    constraints = []
    for band, table in alg.read().items():
        constraints.extend(expansion(band, table, near))
    trials(included)
    verify_graph(constraints)
