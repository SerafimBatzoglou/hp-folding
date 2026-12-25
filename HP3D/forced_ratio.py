"""Endpoint replay for stages 75 through 78 and LOOKAHEAD."""

from fractions import Fraction as F
from pathlib import Path

import diagonal_ratio as old
import remnant
from shortcut_ratio import AXES, SCALE, Form, children, tighten

BASIS = [Form(F(i == j) for j in range(18)) for i in range(18)]
LIMITS = old.LIMITS+[(0, 1)]


def directional(box, successors):
    (xl, xh), (ml, _), (_, rh), (_, vh), (pl, ph) = box
    cap = min(vh, rh, 2*(xh-pl)/3) if successors else vh
    a = min(F(1, 2), xh, xh-pl+cap/2)
    d = max(0, xl-ph-cap/2, xl-2*ph)
    y = max(0, ml-rh-a-vh)
    if successors:
        d = max(d, 2*(xl-ph)/3)
        y = max(y, xl)
    return a, d, y, max(F(0), pl-cap/2), max(0, xl-2*a, 2*pl-xh-cap)


def program(box, *, endcap=False, exchange=False, runtrade=False, lookahead=False,
            refined=False, contour=False, successors=False):
    refined = refined or contour
    lookahead = lookahead or refined
    runtrade = runtrade or lookahead
    exchange = exchange or runtrade
    inherited, _ = old.program(box, 16)
    table = [Form(tuple(row)+(0,)) for row in inherited]
    e, x, m, r, v, p, Z, P, V, W, D, A, B, C, H, S, Q, diff = BASIS
    (xl, xh), (ml, mh), (rl, rh), (_, vh), (pl, ph) = box
    a, d, y, pairs, triple = directional(box, successors)
    f = max(0, xl-ph)
    k, q = max(0, 1-mh-rh), max(0, rl-vh)
    b, c = F(5, 2)-a, F(9, 2)-(2+3*mh)*a
    u = max(0, ml-rh, q+xl)
    anchor = pairs*q
    first = d*y
    both = triple*(u-q)+anchor
    unit = F(1, 2)*(triple*(u-y)+pairs*y)
    credit = (unit*(2*p-x)+(d*(triple*(ml-q)+anchor)
              +(both+anchor)*(both+first)/4+both*first/2+anchor*(F(1, 2)*anchor+first))*e)
    # Original SPAN first price, then the improvement due to vacancies.
    prev = b*(k*d+q)
    extra = min(1, max(0, (6-3*a*(1+mh))*y/mh-1)) if mh else 0
    later = [F(5, 2)*(k*max(0, d-((j-3)//2)*rh) if j % 2
                       else max(0, ml-j*rh-a-vh)) for j in range(2, 7)]
    gamma = min(c*d, F(9, 2)*pairs)
    iso = r+2*x-p-m+v
    if successors:
        # Reconstruct the two SPAN bounds before spending the run term.
        theta = min(1, (6-3*a*(1+mh))*y/mh) if mh else 0
        raw = table[52]+(max(F(3, 2), F(9, 2)-5*xh)-c)*H+B+theta*A
        raw -= (1+theta)*(D+A)/2
        if mh:
            raw -= k*c*D/mh+gamma*(V/mh-max(0, vh-rl)*e)
        if ml:
            raw -= (1-mh)*c*d*(v-V/ml)
        other = raw-(F(9, 2)*pairs-gamma)*(2*V/mh-v) if mh else raw
    else:
        raw, other = (table[i]+prev*(x-2*p-v) for i in (170, 193))
    for version in range(5):
        base = (other if version == 1 else raw)+extra*A-credit
        price = prev+extra*ml*d+unit
        if version == 2:
            base -= (F(9, 2)*pairs-gamma)*iso
        if version >= 3:
            coefficient = F(9, 2)*pl-gamma+(c*d*d if k else 0)
            if version == 4:
                coefficient -= (b*k+extra*ml)*a/4
                price += (b*k+extra*ml)*(f-d)
            if ml:
                coefficient -= (1-mh)*c*min(vh, rh)/4
                release = c*(f-d)
                if version == 4:
                    coefficient -= (1-mh)*b*min(vh, rh)/2
                    release += b*max(0, xl-2*ph-min(vh, rh))
                base -= (1-mh)*release*(v-V/ml)
            base -= coefficient*diff
        prices = [price]+later
        for t in range(1, 7):
            weight = min(F(t, t-j)*prices[j] for j in range(t))
            source = x-(1+F(1, t))*p
            for upper in (v, r, V/ml if ml else source):
                table.append(base-weight*(source-upper))
    assert len(table) == 379
    groups = x+v-p-(V/mh if mh else 0*e)
    for width in (8, 11, 14, 17, 22, 30):
        gain = F(5, 6)-F(5, 2*width)
        table.append(Q-F(8, 3)*e-m+v-gain*(e-x-v)+(12*gain+5*width-17)*groups)
    table.append(V-ml*iso)
    for j, (slope, cost) in enumerate(((F(767, 163), F(2604, 163)), (F(1247, 271), F(5865, 542)),
                                       (F(313, 71), F(399, 71)), (F(24967, 5573), F(40677, 5573)),
                                       (F(27157, 6011), F(49875, 6011)))):
        table.append(table[165+j]-(cost-slope-1)*iso)
    for weights in remnant.WEIGHTS:
        slope, cost = remnant.rates(weights)
        for amount in (0*e, iso, 2*V/mh-v if mh else 0*e, diff):
            table.append(Q-slope*(e-m+v)+cost*r-(cost-slope)*amount)
    t = max(0, (xl+xh-pl-ph)/2)
    table.extend((v-diff, r-diff, 2*p-diff, D-2*t*(Z-P)+t*t*m+mh*vh*diff/4))
    assert len(table) == 423
    if endcap or exchange:
        big = (6-3*a*(1+mh))*y
        mix = min(F(1), big/mh) if mh else F(0)
        sigma = b*k+((b*q+unit)/a if a else 0)
        nu = min(ml+sigma, (big-mh+sigma+F(5, 2)*k)/2, F(5, 2)*(k+y), F(9, 2)*k)
        for version in range(4):
            if not mh or nu <= 0:
                table.append(table[170])
                continue
            base = (other if version == 1 else raw)-credit
            base += (3-mix)*A/2-((1-mix)/2+nu/mh)*D
            if version == 2:
                base -= (F(9, 2)*pairs-gamma)*iso
            if version == 3:
                coefficient = F(9, 2)*pl-gamma+(c*d*d if k else 0)
                if ml:
                    coefficient -= (1-mh)*(c+b)*min(vh, rh)/4
                    base -= (1-mh)*(c*(f-d)+b*f)*(v-V/ml)
                base -= coefficient*diff
            elif ml:
                base -= (1-mh)*b*d*(v-V/ml)
            table.append(base)
        if exchange:
            if mh and nu > 0:
                tail = max(0, rl-2*vh)
                single = max(0, ml-xh-2*vh)
                swap = 2*(tail-mh*min(tail, a))
                gift = swap*triple*e+2*(1-xh)*(single-mh*min(single, a))*V/mh
                second = 5*max(pairs if successors else 0, ml-2*rh-2*a-2*vh)
                more = d*max(0, ml-q)+swap
                saved = min(F(9, 2)*pairs-gamma, F(9, 2)*pairs*(1-mh))
                if runtrade:
                    three = min(F(3, 4)*second, F(5, 2)*k*max(0, pairs-3*vh))
                    four = min(F(2, 3)*second, F(5, 4)*k*max(0, pairs-4*vh),
                               10*max(0, ml-4*rh-2*a-2*vh))
                for version in range(4):
                    base = table[423+version]-gift
                    if not version:
                        base -= saved*V/mh
                    table.append(base)
                    table.append(base-min(second, more)*(p/2-triple*e))
                    table.append(base-more*(2*p-x-triple*e))
                    if runtrade:
                        table.append(base-min(more, three)*(2*p/3-triple*e))
                        table.append(base-min(more, four)*(3*p/4-triple*e))
                    for rate in (nu, min(nu, max(0, big-ml-mh+F(5, 2)*k))):
                        slope = b*k-max(0, rate-ml, 2*rate-big+mh-F(5, 2)*k)
                        price = b*q+unit+slope*(a if slope < 0 else d)
                        weight = max(0, min(second, price))
                        for upper in (v, r, V/ml if ml else x):
                            entry = base+(nu-rate)*D/mh
                            table.append(entry-weight*(x-3*p/2-upper))
                            if runtrade:
                                table.append(entry-min(three, weight)*(x-4*p/3-upper))
                                table.append(entry-min(four, weight)*(x-5*p/4-upper))
            else:
                table.extend([table[170]]*(92 if runtrade else 36))
            if runtrade:
                assert len(table) == 519
                if lookahead:
                    g = m-v
                    if refined:
                        table.append(Q-8*e/3-g-(45*(e-g)-6*g-157*r)/60)
                        if contour:
                            table.append(Q-(988904*(e-g)-565088*r)/224827)
                            return table, (Q-F(3, 4)*(5*e-g/2-3*(r+x+v)/4)
                                           + F(33, 10)*(g-F(37, 250)*e))
                        return table, Q-F(1477, 2000)*(5*e-g/2-3*(r+x+v)/4)
                    table.append(Q-8*e/3-g-(45*(e-g)-6*g-161*r)/60)
                    return table, Q-F(923, 1250)*(5*e-g/2-3*(r+x+v)/4)
                return table, Q-F(2953, 4000)*(5*e-(m-v)/2-3*(r+x+v)/4)
            assert len(table) == 463
            return table, Q-F(369, 500)*(5*e-(m-v)/2-3*(r+x+v)/4)
        return table, Q-F(2951, 4000)*(5*e-(m-v)/2-3*(r+x+v)/4)
    return table, Q-F(3687, 5000)*(5*e-(m-v)/2-3*(r+x+v)/4)


def linked_forms(table, box, *, internal=False, successors=False):
    """LINKED_SHEET sections 1-5 or the 16 INTERNAL_PAIR refinements."""
    e, x, m, r, v, p, _, _, V, *_, Q, diff = BASIS
    (xl, xh), (ml, mh), (rl, rh), (_, vh), (pl, ph) = box
    a, d, y, pairs, triple = directional(box, successors)
    k, q = max(0, 1-mh-rh), max(0, rl-vh)
    eta = F(1, 2)*(triple*(max(0, ml-rh, q+xl)-y)+pairs*y)
    b = F(5, 2)-a
    sigma = b*k+((b*q+eta)/a if a else 0)
    nu = min(ml+sigma, ((6-3*a*(1+mh))*y-mh+sigma+F(5, 2)*k)/2,
             F(5, 2)*(k+y), F(9, 2)*k)
    if not mh:
        return [table[170]]*(16 if internal else 33)
    iso = r+2*x-p-m+v
    lam = V/mh
    linked = diff+2*lam-v
    rows = []
    if nu > 0:
        gamma = min((F(9, 2)-(2+3*mh)*a)*d, F(9, 2)*pairs)
        mean = F(9, 2)*pl-gamma
        left = F(9, 2)*pairs-gamma
        if successors and k:
            merge = (F(9, 2)-(2+3*mh)*a)*d*d
            mean += merge
            left += merge
        tail = max(0, rl-2*vh)
        w = tail-mh*min(tail, a)
        st = max(0, ml-xh-2*vh)
        guard = mh*min(vh, rh, a)
        gifts = [2*(1-xh)*(st-mh*min(st, a))*lam,
                 2*(1-xh)*((st+guard)*lam-guard*(x-p))]
        coef = 2*w+d*max(0, ml-q)
        base = table[426]+mean*diff-2*w*triple*e-coef*(2*p-x-triple*e)
        t = max(0, 2*pl-xh)
        options = [(0, 0*e)]
        final = F(9, 2)*pairs*(1-mh)
        budget = min(final, left) if internal else left
        ends = r-v+lam if internal else r-v
        if t:
            tau = min(2*t, budget)
            safe = pairs if successors else triple
            beta = min(F(5, 2), F(5, 2)*safe/a, tau*mh/a, coef/(a*(2-ml))) if a else 0
            extra = tau*(ends-w*e-mh*(x-p))+(tau*mh-beta*a)*lam
            extra += beta*(max(0, xl-ph)**2*e-vh*diff/4)
            options.append((tau, extra-(rh-w)*diff))
            tau = min(2*t*(1-mh), budget)
            extra = tau*(ends-w*e/(1-mh)) if mh < 1 else 0*e
            options.append((tau, extra-(rh-w)*diff))
        else:
            options *= 3
        for mode in range(4):
            for gift in gifts:
                for tau, extra in options[int(internal):]:
                    payment = ((mean-tau)*diff, (mean-tau)*linked, (left-tau)*iso,
                               min(left-tau, final-tau if internal else final)*lam)[mode]
                    rows.append(base-gift-payment-extra)
    else:
        rows.extend([table[170]]*(16 if internal else 24))
    if internal:
        assert len(rows) == 16
        return rows
    for ca, cb, div in ((246015, 449680, 53002), (24024, 44044, 5175),
                        (52360, 147070, 11093)):
        for amount in (iso, diff, linked):
            rows.append(Q-(ca*(e-m+v)-cb*r+(cb-ca)*amount)/div)
    assert len(rows) == 33
    return rows


def further(box, mixtures):
    """Five strip-slab mixtures, four matching inequalities, three product bounds."""
    e, x, m, r, v, p, Z, P, V, _, D, _, _, C, H, _, Q, diff = BASIS
    (xl, xh), (ml, mh), (_, rh), (vl, vh), (pl, ph) = box
    g = m-v
    rows = [Q-(a*(e-g)-b*r+c*g)/30000 for a, b, c in mixtures]
    assert len(rows) == 5
    rows.extend((2*(x-p)-3*diff, 2*V-ml*diff, g-r-x-diff,
                 2*(x-p+v)-4*V/mh-3*diff if mh else v-diff))
    cap = min(vh, rh, 2*(xh-pl)/3)
    mid = max(0, (xl+xh-pl-ph)/2)
    beta = mid*(ml+mh)/2
    rows.extend((C-2*beta*(Z-P)+beta**2*e, D-2*mid*(Z-P)+mid**2*m+mh*cap*diff/4,
                 H-(xh-pl)*(r-v)-(rh-vl)*(x-p-(xh-pl)*e)))
    return rows


def upstream_credit(table, box):
    """Add guaranteed gains of the replacement walk to the CASCADE bounds."""
    if table[423] is table[170]:
        return
    e, x, _, _, _, p, _, _, V, *_, diff = BASIS
    (_, xh), (ml, mh), (_, rh), (vl, vh), (pl, ph) = box
    _, d, _, pairs, _ = directional(box, True)
    cap = min(vh, rh, 2*(xh-pl)/3)
    extra = max(0, ml-rh-vh-ph-cap/2) if 2*pl > xh else 0
    gain = F(3, 2)*((pl+vl)*p-cap*diff/4+(vl+pairs)*V/mh+extra*(2*p-x))
    if ml and d >= min(vh, rh):
        safe = max(0, ml-xh-2*vh-rh, d-min(vh, rh))
        gain += ((1-mh)*safe+ml*(vl+pairs))*(x-p-V/ml)
    gain *= max(0, 1-mh-2*rh)**2
    for i in (*range(423, 519), *range(532, 556), *range(566, 582)):
        table[i] -= gain


def guarded_credit(table, box):
    """Replace the CASCADE gain by the two guarded estimates in GUARDED."""
    if table[423] is table[170]:
        return
    _, x, _, _, v, p, _, _, V, *_, diff = BASIS
    (xl, xh), (ml, mh), (_, rh), (vl, vh), (pl, ph) = box
    a, d, _, pairs, _ = directional(box, True)
    cap = min(vh, rh, 2*(xh-pl)/3)
    avg, n = max(0, xl-ph), min(vh, rh)
    ell = V/mh
    safe = max(0, ml-xh-2*vh-rh, d-n)
    k3 = max(0, 1-mh-2*rh)
    common = vl+pairs+ml*(d+vl)
    stable = 0
    if 10*pl > 7*xh:
        extra = max(0, ml-rh-vh-ph-cap/2-ml*(a+vh))
        joint = ((1+ml)*vl+pl+ml*avg)*p-(1-ml)*cap*diff/4
        joint += 2*common*ell+extra*(2*p-x)
    else:
        cost = max(0, (1+2*ml)*vl+4*ml*xl+(1-4*ml)*(pl if 4*ml <= 1 else ph)-2*ml*n)
        joint = (xl+vl-(1-ml)*rh)*p+vl*ell+(1-ml)*pl*(diff+2*ell-v)
        joint += ml*(avg+vl)*p+cost*ell-abs(1-4*ml)*n*diff/4
        if 2*pl > xh:
            joint += (1-mh)*d*(2*p-x)
        stable = F(3, 2)*common*(pl+vl/2)
        stable += max(0, avg-n)*((1-mh)*safe+ml*(vl+pairs)+vl)
    gain = F(3, 2)*joint
    if ml:
        gain += ((1-mh)*safe+ml*(vl+pl)+vl)*(x-p-V/ml)-ml*n*diff/4
    gain = k3**2*gain+4*k3*stable*(diff+2*ell-v)
    for i in (*range(423, 519), *range(532, 556), *range(566, 582)):
        table[i] -= gain


def check(*, endcap=False, exchange=False, runtrade=False, lookahead=False,
          refined=False, contour=False, balance=None, midpoint=0, strips=None,
          consistency=False, coupled=False, linked=False, slabs=None, internal=False,
          mixtures=None, upstream=False, guarded=False, pair_groups=False, triple_rate=False):
    if triple_rate:
        assert balance is None and not strips and not midpoint and not pair_groups
        balance = ('triple_rate_dual.txt', 0, 0, 0, 0)
    elif pair_groups:
        assert balance is None and not strips and not midpoint
        balance = ('pair_groups_dual.txt', 0, 0, 0, 0)
    successors = mixtures is not None
    assert not guarded or upstream
    assert not upstream or successors
    if successors:
        assert internal and slabs and linked and coupled and consistency and strips
    name = 'endcap_dual.txt' if endcap else 'forced_dual.txt'
    if exchange:
        name = 'exchange_dual.txt'
    if runtrade:
        name = 'runtrade_dual.txt'
    if lookahead:
        name = 'lookahead_dual.txt'
    if refined:
        name = 'refined_dual.txt'
    if contour:
        name = 'contour_dual.txt'
    if balance is not None:
        name, ag, ax, al, c, *band = balance
        assert len(band) in (0, 2)
        contour = True
    if midpoint:
        name = 'midpoint_dual.txt'
        contour = True
    if strips:
        name, target, rates = strips
        contour = True
    source = iter(Path(__file__).with_name(name).read_text().splitlines())
    stack = [([(F(0), F(1))]*5, 0)]
    count = depth = entries = 0
    best = F(1)
    while stack:
        box, level = stack.pop()
        box = tighten(box)
        line = next(source)
        if len(line) == 1 and line in AXES:
            stack.extend((part, level+1) for part in children(box, AXES.index(line)))
            continue
        assert line.startswith('! ')
        count += 1
        depth = max(depth, level)
        table, goal = program(box, endcap=endcap, exchange=exchange, runtrade=runtrade,
                              lookahead=lookahead, refined=refined, contour=contour,
                              successors=successors)
        if balance is not None or midpoint or strips:
            e, x, m, r, v, *_, Q, _diff = BASIS
            g, ell = m-v, x+v
            assert len(table) == 521
            table.append(2*r-v)
            upper = 5*e-g/2-3*(r+ell)/4
            if strips:
                for a, b, c in rates:
                    table.append(Q-(a*e-(b-200)*g-c*r)/200)
                if consistency:
                    upper -= (57*ell-69*r-12*g)/8500
                if coupled:
                    # COUPLED. Delta + 2 lambda <= v + min(v,R).
                    cap = box[1][1]
                    if cap:
                        used = _diff+2*BASIS[8]/cap
                        table.extend((r+v-used, 2*v-used))
                    else:
                        table.extend((v-_diff, r-_diff))
                if linked:
                    assert len(table) == 532
                    table.extend(linked_forms(table, box, successors=successors))
                goal = Q-F(target, 100000)*upper
                if slabs:
                    assert len(table) == 565
                    rows, slope, offset = slabs
                    for a, b, scale in rows:
                        table.append(Q-(a*(e-g)-b*r)/scale)
                    goal += (slope*g-offset*e)/100000
                    if internal:
                        assert len(table) == 566
                        table.extend(linked_forms(table, box, internal=True, successors=successors))
                        if successors:
                            assert len(table) == 582
                            table.extend(further(box, mixtures))
                            if guarded:
                                guarded_credit(table, box)
                            elif upstream:
                                upstream_credit(table, box)
            elif midpoint:
                table.append(Q-(709*e-74*g-82*r)/200)
                goal = Q-F(midpoint, 100000)*upper
            else:
                if triple_rate:
                    assert len(table) == 522
                    table.extend([2*r-g, v-x, -BASIS[5], Q-(741*e-65*g-200*r)/200])
                elif pair_groups:
                    assert len(table) == 522
                    table.extend([2*r-g, v-x, -BASIS[5], Q-(741*e-330*r)/200])
                if band:
                    lo, hi = band
                    table.extend((g-F(lo, 100)*e, F(hi, 100)*e-g))
                goal = Q-3*upper/4+(ag*g+ax*x+al*ell-c*e)/100000
        remainder = SCALE*goal
        for item in line.split()[1:]:
            index, coefficient = map(int, item.split(':'))
            assert 0 <= index < len(table) and coefficient > 0
            assert all(isinstance(a, (int, F)) for a in table[index])
            remainder -= coefficient*table[index]
            entries += 1
        value = remainder[0]+sum(min(l*t, h*t) for (l, h), t in zip(box+LIMITS, remainder[1:]))
        assert value > 0, (count, box, value)
        best = min(best, value/SCALE)
    assert next(source, None) is None
    print(count, 'leaves, depth', depth, 'entries', entries, 'minimum', best, flush=True)
    return best


if __name__ == '__main__':
    check()
