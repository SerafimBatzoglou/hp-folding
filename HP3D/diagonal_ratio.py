"""Exact rational comparison in DIAGONAL.md using two trees of nonnegative weights."""

from fractions import Fraction as F
from pathlib import Path
from shortcut_ratio import AXES, SCALE, Form, children, tighten

if not __debug__:
    raise RuntimeError('Use assertions')

BASIS = [Form(F(i == j) for j in range(17)) for i in range(17)]
LIMITS = [(0, 1)]*9+[(0, 10)]*2


def rows(box):
    lo, hi = zip(*box)
    e, x, m, r, v, p, Z, P, V, W, D, A, B, C, H, S, Q = BASIS
    g, l = m-v, x+v
    table = [g-r-x, g-l, x-p, e-g-r, g+v+p-2*x-r, g-l+r+p-x, Z-P-V]
    for i, j, value in ((0, 1, Z), (4, 1, P), (4, 2, W), (3, 1, V), (2, 1, V)):
        for a, b, sign in ((lo, lo, 1), (hi, hi, 1), (lo, hi, -1), (hi, lo, -1)):
            if value == V and sign > 0:
                continue
            table.append(sign*(value-a[i]*BASIS[j+1]-b[j]*BASIS[i+1]+a[i]*b[j]*e))

    mid = (hi[0]+lo[0])/2
    for gain, loss in ((D, 2*P), (A, 4*P+2*V), (B, 3*P+V)):
        table.extend((gain-2*mid*Z+mid*mid*m+hi[0]*loss, gain-lo[0]*(Z-loss)))
    for c in (F(1, 20), F(1, 10), F(1, 8), F(3, 20), F(1, 5)):
        table.append(C-2*c*(Z-P)+c*c*e)
    table.extend((H-max(0, lo[0]-hi[4])*(r-v),
                  H-max(0, lo[2]-hi[3])*(x-p), H-lo[0]*r+W+hi[0]*v))
    table.extend((S-(726*e-109*g-122*r)/200, S-(49*e+6*g-45*r)/15,
                  S-(10*e+g-11*r)/3, Q-(35*e+12*g-9*x)/12))
    col = g+r+(l+x)/2
    for a, b in ((F(43, 100), F(11, 200)), (F(3, 10), F(9, 100)), (F(46, 100), F(68, 1000))):
        u = F(1, 2)-2*a*a-a*b-7*b*b/2
        assert 4*a+b-2+u/2 < 0
        tangent = (4*a+b-2)*col+(a+7*b)*x+u*(e+x+col)/2
        y = 4*e+g-6*x-v/2+tangent
        table.extend((Q-y+g+2*r, Q-y+2*g-x))
    table.extend((Q-(4*e-2*r-l-5*x), Q-4*e+(35*g+36*r+36*l+247*x)/53))
    for a in (F(1, 20), F(1, 10), F(1, 5)):
        table.append(Q-7*e/2-g+9*x/2-7*((2*a+a*a)*x-a*a*e)/(2*(1+a)**2))
    gain = max(F(3, 2), F(9, 2)-5*hi[0])
    table.append(Q-(7*e/2+g-7*Z-2*V+5*P/2-9*W/2+D+A+B+3*C/2+gain*H))
    assert len(table) == 53
    u = 5*e-g/2-3*(r+l)/4
    goals = ((3*S+Q)/4-F(7305, 10000)*u,
             Q-3*u/4+F(63, 20)*(x-F(47, 1000)*e),
             Q-F(731, 1000)*u)
    return table, goals


def program(box, job):
    if job == 16:
        table, _ = program(box, 15)
        e, x, m, r, v, p, Z, P, V, W, D, A, B, C, H, S, Q = BASIS
        (xl, xh), (ml, mh), (rl, rh), (_, vh), (pl, ph) = box
        a = min(F(1, 2), xh, xh-pl+vh/2)
        inner = max(0, xl-2*a, 2*pl-xh-vh)
        both = max(0, ml-rh)
        safe = max(0, ml-rh-a-vh)
        target = inner*(both-safe)+max(0, pl-vh/2)*safe
        credit = F(1, 4)*max(inner, 2*pl-xh)*target*(2+both)
        table.extend(line-credit*e for line in table[170:188]+table[193:211])
        f = max(0, xl-ph-vh/2, xl-2*ph)
        extra = min(1, max(0, (6-3*a*(1+mh))*safe/mh-1)) if mh else 0
        k, q = max(0, 1-mh-rh), max(0, rl-vh)
        old = (F(5, 2)-a)*(k*f+q)
        rates = [old+extra*ml*f]
        for j in range(2, 7):
            if j % 2:
                rates.append(F(5, 2)*k*max(0, f-min(vh, rh)-((j-3)//2)*rh))
            else:
                rates.append(F(5, 2)*max(0, ml-j*rh-a-vh))
        for index in (170, 193):
            raw = table[index]+old*(x-2*p-v)+extra*A-credit*e
            for t in range(1, 7):
                weight = min(F(t, t-j)*rates[j] for j in range(t))
                base = x-(1+F(1, t))*p
                for upper in (v, r, V/ml if ml else base):
                    table.append(raw-weight*(base-upper))
        assert len(table) == 289
        return table, Q-F(1843, 2500)*(5*e-(m-v)/2-3*(r+x+v)/4)
    if job in (14, 15):
        table, _ = program(box, 13)
        e, x, m, r, v, p, Z, P, V, W, D, A, B, C, H, S, Q = BASIS
        (xl, xh), (ml, mh), (rl, rh), (_, vh), (pl, ph) = box
        a = min(F(1, 2), xh, xh-pl+vh/2)
        c, b = F(9, 2)-(2+3*mh)*a, F(5, 2)-a
        f = max(0, xl-ph-vh/2, xl-2*ph)
        gamma = min(c*f, F(9, 2)*max(0, pl-vh/2))
        k, q = max(0, 1-mh-rh), max(0, rl-vh)
        theta = min(1, (6-3*a*(1+mh))*max(0, ml-rh-a-vh)/mh) if mh else 0
        rates = [((1+theta)*ml+b*k)*f+b*q]
        for j in range(2, 7):
            if j % 2:
                rates.append(F(5, 2)*k*max(0, f-min(vh, rh)-((j-3)//2)*rh))
            else:
                rates.append(F(5, 2)*max(0, ml-j*rh-a-vh))
        raw = table[52]+(max(F(3, 2), F(9, 2)-5*xh)-c)*H+B+theta*A
        if mh:
            raw -= k*c*D/mh+gamma*(V/mh-max(0, vh-rl)*e)
        if ml:
            raw -= (1-mh)*c*f*(v-V/ml)
        for t in range(1, 7):
            weight = min(F(t, t-j)*rates[j] for j in range(t))
            base = x-(1+F(1, t))*p
            for upper in (v, r, V/ml if ml else base):
                table.append(raw-weight*(base-upper))
        assert len(table) == 165
        if job == 15:
            g = m-v
            slabs = [(F(767, 163), F(2604, 163)), (F(1247, 271), F(5865, 542)),
                     (F(313, 71), F(399, 71)), (F(24967, 5573), F(40677, 5573)),
                     (F(27157, 6011), F(49875, 6011))]
            for slope, cost in slabs:
                table.append(Q-slope*(e-g)+cost*r)
            raw -= (1+theta)*(D+A)/2
            rates[0] = b*(k*f+q)
            for t in range(1, 7):
                weight = min(F(t, t-j)*rates[j] for j in range(t))
                base = x-(1+F(1, t))*p
                for upper in (v, r, V/ml if ml else base):
                    table.append(raw-weight*(base-upper))
            bridges = 2*V/mh-v if mh else 0*e
            for i, (slope, cost) in enumerate(slabs):
                table.append(table[165+i]-(cost-slope-1)*bridges)
            bonus = (F(9, 2)*max(0, pl-vh/2)-gamma)*bridges
            table.extend(line-bonus for line in table[170:188])
            groups = x+v-p-(V/mh if mh else 0*e)
            for width in range(6, 17, 2):
                gain = F(5, 6)-F(5, 2*width)
                penalty = (2*width+4)*gain+5*width-15
                table.append(Q-F(8, 3)*e-g-gain*(e-x-v)+penalty*groups)
            assert len(table) == 217
            return table, Q-F(737, 1000)*(5*e-g/2-3*(r+x+v)/4)
        return table, Q-F(2947, 4000)*(5*e-(m-v)/2-3*(r+x+v)/4)
    if job == 13:
        table, _ = program(box, 12)
        e, x, m, r, v, p, Z, P, V, W, D, A, B, C, H, S, Q = BASIS
        (xl, xh), (ml, mh), (rl, rh), (_, vh), (pl, ph) = box
        a = min(F(1, 2), xh, xh-pl+vh/2)
        c, b = F(9, 2)-(2+3*mh)*a, F(5, 2)-a
        f = max(0, xl-ph-vh/2, xl-2*ph)
        k = max(0, 1-mh-rh)
        weight = min(((ml+b*k)*f+b*max(0, rl-vh))/3, F(5, 4)*max(0, ml-2*rh-a),
                     F(5, 2)*k*max(0, f-min(vh, rh)))
        raw = table[52]+(max(F(3, 2), F(9, 2)-5*xh)-c)*H+B
        raw -= k*c*D/mh if mh else 0*e
        for upper in (v, r, V/ml if ml else x-4*p/3):
            table.append(raw-weight*(3*x-4*p-3*upper))
        gain = min(c*f, F(9, 2)*max(0, pl-vh/2))
        bonus = gain*(V/mh-max(0, vh-rl)*e) if mh else 0*e
        table.extend(line-bonus for line in table[104:119]+table[126:129])
        assert len(table) == 147
        return table, Q-F(1473, 2000)*(5*e-(m-v)/2-3*(r+x+v)/4)
    if job == 12:
        table, _ = program(box, 11)
        e, x, m, r, v, *_, Q = BASIS
        for k in range(2, 9):
            c = 6-F(3, 2*k)
            beta = max(min(c*(2*k-t), (12-c)*t-max(0, 2*t-3))
                       if t <= k else c*(2*k-t) for t in range(1, 2*k+1))
            table.append(Q-(c-1)*(e-m+v)+(beta-c)*r)
        return table, Q-F(589, 800)*(5*e-(m-v)/2-3*(r+x+v)/4)
    if job in (10, 11):
        table, _ = program(box, 8)
        e, x, m, r, v, p, Z, P, V, W, D, A, B, C, H, S, Q = BASIS
        (xl, xh), (ml, mh), (rl, rh), (_, vh), (pl, ph) = box
        a = min(F(1, 2), xh, xh-pl+vh/2)
        c = F(9, 2)-a*(2+3*mh)
        b = F(5, 2)-a
        k = max(0, 1-mh-rh)
        f = max(0, xl-ph-vh/2)
        target = max(0, ml-2*rh-a)
        gap = max(0, rl-vh)
        weight = min((ml+b*k)*f+b*gap, 5*target)
        raw = table[52]+(max(F(3, 2), F(9, 2)-5*xh)-c)*H+B
        raw -= k*c*D/mh if mh else 0*e
        for term in (x-3*p/2-v, x-3*p/2-r, x-3*p/2-V/ml if ml else 0*e):
            table.append(raw-weight*term)
        raw = raw-B-(k*b*B/mh if mh else 0*e)
        for bonus in (max(0, xl-2*ph-min(rh, vh))*(r-v), gap*(x-2*p-v),
                      gap*(x-2*p-r), gap*(x-2*p-V/ml) if ml else 0*e):
            table.append(raw-b*bonus)
        assert len(table) == 111
        if job == 11:
            strong = max(f, xl-2*ph)
            single = max(0, xl-2*ph-min(vh, 2*ph))
            weak = max(0, single-2*min(vh, rh))
            for line in table[107:111]:
                if ml:
                    owners = v-V/ml
                    table.append(line-(1-mh)*(c*strong+b*weak)*owners)
                    table.append(line-(1-mh)*((c*strong+b*single)*owners-2*b*vh*V/ml))
                else:
                    table.extend((line, line))
            return table, Q-3*(5*e-(m-v)/2-3*(r+x+v)/4)/4+F(14, 5)*(x-F(51, 1000)*e)
        return table, Q-F(92, 125)*(5*e-(m-v)/2-3*(r+x+v)/4)
    table, goals = rows(box)
    if job >= 2:  # PORTS can choose the strip on each core.
        table.append(BASIS[-1]-BASIS[-2])
    if job in (3, 4, 5, 6, 7, 8, 9):
        e, x, m, r, v, p, Z, P, V, W, D, A, B, C, H, S, Q = BASIS
        g = m-v
        (xl, xh), (ml, mh), (rl, rh), (_, vh), (_, ph) = box
        isolated = 2*V/mh-v if mh else 0*e
        table.extend([200*S-690*e+40*g+42*r, 200*S-740*e+192*g+96*r,
                      3*S-10*e-g+11*r-9*isolated, 15*S-49*e-6*g+45*r-36*isolated])
        old = max(F(3, 2), F(9, 2)-5*xh)
        start = table[52]-(F(9, 2)-2*xh-3*xh*mh-old)*H
        gap = max(0, rl-vh)
        for bonus in (max(0, xl-2*ph-min(rh, vh))*(r-v), gap*(x-2*p-v),
                      gap*(x-2*p-r), gap*(x-2*p-V/ml) if ml else 0*e):
            table.append(start-(F(5, 2)-xh)*bonus)
        optimum = 5*e-g/2-3*(r+x+v)/4
        if job in (5, 6, 7, 8, 9):
            for a, b, t in ((4, 19, 2), (12, 74, 5), (8, 59, 3), (14, 112, 5),
                            (9, 37, 5), (55, 216, 32), (3, 29, 1), (31, 327, 10),
                            (16, 182, 5)):
                raw = 3*t*S-(8*t+a)*e-(3*t-a)*g+b*r
                table.extend((raw, raw-(b-a)*isolated))
            if job in (6, 7, 8, 9):
                _, (ml, mh), (rl, rh), (_, vh), (pl, ph) = box
                net = max(F(3, 2), F(9, 2)-2*xh-3*xh*mh)
                ratio = max(F(0), 1-mh-rh)/mh if mh else F(0)
                gain = ratio*(net*D+(F(5, 2)-xh)*B)
                for i in range(58, 62):
                    table.append(table[i]-gain)
                t = max(0, (xl+xh-pl-ph)/2)
                u = max(0, (xl+xh-2*pl-2*ph-vh)/2)
                table.append(D-2*t*(Z-P)+t*t*m+vh*mh*v/4)
                table.append(A-2*u*(Z-2*P-V)+u*u*m+9*vh*mh*v/4)
                table.append(B-max(0, xl-ph)*(Z-2*P-V)+vh*(mh*v+V)/2)
                if job in (8, 9):
                    assert len(table) == 87
                    for i, j in ((29, 9), (38, 8), (22, 6), (45, 9)):
                        a, b = F(i, 100), F(j, 100)
                        u = F(1, 2)-2*a*a-a*b-7*b*b/2
                        c = 4*a+b-2+u/2
                        assert c <= 0 and 2-2*c-a-7*b-u >= 0
                        for t in (p+V/mh if mh else p, 2*x+2*v-m):
                            col = g+r+x+v/2-2*t
                            y = 4*e+g-6*x-v/2+2*t+c*col+(a+7*b)*(x-t)+u*(e+x-2*t)/2
                            table.extend((Q-y+g+2*r, Q-y+2*g-x))
                    table.append(V-ml*(2*x+2*v-m-p))
                    if job == 8:
                        return table, Q-F(1471, 2000)*optimum
                    return table, Q-3*optimum/4+F(29, 10)*(x-e/20)
                if job == 6:
                    return table, Q-F(3671, 5000)*optimum
                return table, Q-3*optimum/4+F(16, 5)*(x-F(19, 400)*e)
            return table, Q-F(1467, 2000)*optimum
        if job == 4:
            return table, Q-3*optimum/4+F(16, 5)*(x-F(189, 4000)*e)
        return table, Q-F(7331, 10000)*optimum
    return table, goals[job]


def check(job):
    name = {2: 'ports_dual.txt', 3: 'tariff_dual.txt',
            4: 'tariff_match.txt', 5: 'six_dual.txt', 6: 'lift_dual.txt',
            7: 'lift_match.txt', 8: 'contract_dual.txt',
            9: 'contract_match.txt', 10: 'duet_dual.txt',
            11: 'release_match.txt', 12: 'shelf_dual.txt',
            13: 'trio_dual.txt', 14: 'vacancy_dual.txt',
            15: 'span_dual.txt', 16: 'streak_dual.txt'}.get(job, f'diagonal_{job}.txt')
    cert = Path(__file__).with_name(name)
    lines = iter(cert.read_text().splitlines())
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
        table, goal = program(box, job)
        rest = SCALE*goal
        for pair in line.split()[1:]:
            i, coeff = map(int, pair.split(':'))
            assert 0 <= i < len(table) and coeff > 0
            assert all(isinstance(term, (F, int)) for term in table[i])
            rest -= coeff*table[i]
            terms += 1
        limits = box+LIMITS
        left = rest[0]+sum(min(a*c, b*c) for (a, b), c in zip(limits, rest[1:]))
        assert left > 0
        lower = min(lower, left/SCALE)
    assert next(lines, None) is None
    print(job, leaves, 'boxes, depth', depth, 'terms', terms, 'slack >=', lower)
    return lower


if __name__ == '__main__':
    check(0)
    check(1)
