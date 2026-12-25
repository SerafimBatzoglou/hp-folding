"""Exact coefficient replay of the combined matching and triple certificate."""

from fractions import Fraction as F
from pathlib import Path

import directional_checks as base
import forced_ratio as old
from shortcut_ratio import AXES, SCALE, Form, children, tighten
from triple_profile import facets

if not __debug__:
    raise RuntimeError('Use assertions')

FACETS = [t for t in facets() if t[6] <= 0]
BASIS = [Form(F(i == j) for i in range(21)) for j in range(21)]


def program(box, *, numerator=75000, variants=None, raw=None):
    table = base.forms(box)
    active = table[423] is not table[170]
    if raw is not None and active and box[1][1]+2*box[2][1] < 1:
        from mixed_forms import RAW
        raw.extend(table[i] for i in RAW)
    old.guarded_credit(table, box)
    if variants is not None:
        from split_guard import adjust
        variants.extend(adjust(table, box, active))
    table = [Form(tuple(form)+(0, 0, 0)) for form in table]
    assert len(table) == 594
    e, x, m, r, v, p, _, _, V, *_, score, delta, lam, t, w = BASIS
    g = m-v
    table.extend([score-(4404622612*(e-g)-1769960708*r)/10**9,
                  score-(741*e-65*g-200*r-250*t)/200,
                  score-(704*e-31*g-148*r-140*(g-r-t))/200])
    data = e, g, r, x, v, 2*p, delta, 2*lam, t, w
    for row in FACETS:
        table.append(sum((i*c for i, c in zip(row, data, strict=True) if i), 0*e))
    low, high = box[1]
    table.extend([V-low*lam, high*lam-V])
    assert len(table) == 640
    upper = 5*e-g/2-3*(r+x+v)/4-(57*(x+v)-69*r-12*g)/8500
    return table, score-F(numerator, 100000)*upper, t


def isolated_rows(*, return_bounds=False):
    """Substitute each joint lower bound on Z into JOINT_BONUS (5)."""
    from isolated_profile import facets as joint_facets
    e, x, mu, r, v, p = BASIS[:6]
    score, delta, lam, triples, quads = BASIS[16:]
    g = mu-v
    events = (e, g, r, x, v, 2*p, delta, 2*lam, triples, quads)
    rows = []
    for row in joint_facets():
        if row[-1] > 0 and row[6] <= 0:
            value = sum((a*u for a, u in zip(row[:-1], events, strict=True)), 0*e)
            if return_bounds:
                rows.append(-value/row[-1])
            else:
                rows.append(200*score-714*e+72*g+112*r-10*triples+75*value/row[-1])
    assert len(rows) == 15
    return rows


def check(path, slope, target, *, mean=False, prices=(), constraints=(), numerator=75000,
          isolated=False, ridge=False, broad=False, extended=False, slabs=0, split=False,
          steep=False, returns=False, burst=False, squeeze=False, odd=False, paired=False,
          coupled=False, prism=False, shared=False, routes=False, mixed=False):
    assert not mixed or routes
    assert not routes or shared
    assert not shared or prism
    assert not prism or coupled
    assert not coupled or (paired and not broad)
    limit = 74765 if mixed else 74745 if routes else 74725 if shared else 74710 if prism else 74700
    assert not paired or (odd and ridge and numerator < limit)
    assert not odd or squeeze
    assert not squeeze or burst
    assert not returns or steep
    assert not burst or returns
    assert not steep or split
    assert not split or slabs == 3
    assert slabs in (0, 1, 3) and (not slabs or (extended and not broad))
    assert mean or not (prices or constraints)
    assert not (ridge or broad or extended) or isolated
    assert not isolated or (mean and not prices and not constraints)
    extra = isolated_rows() if isolated else ()
    if slabs:
        from slab_mix import PRICES
        e, _, mu, r, v = BASIS[:5]
        score, g = BASIS[16], mu-v
        mix = []
        if slabs == 3:
            for a, b in PRICES[:2]:
                for y in isolated_rows(return_bounds=True):
                    mix.append(score-(a*(e-g)-b*r+(b-a)*y)/10**9)
        a, b = PRICES[-1]
        assert a == b
        if odd:
            from odd_mix import RATE
            mix.append(score-F(*RATE)*(e-g-r))
        else:
            mix.append(score-a*(e-g-r)/10**9)
    source = iter(Path(path).read_text().splitlines())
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
        variants = [] if split else None
        raw = [] if mixed else None
        table, goal, t = program(box, numerator=numerator, variants=variants, raw=raw)
        if mean:
            e, _, mu, r, v = BASIS[:5]
            score, g = BASIS[16], mu-v
            for a, c in ((174, 357), (176, 415), (178, 481),
                         (180, 558), (183, 734), (185, 918)):
                table.append(score-(a*(e-g)+176*g-(c+27)*r)/48)
            table.append(score-(728*e-75*g-310*r)/200)
            for a, b, c in prices:
                table.append(score-(a*e-b*g-c*r)/200)
            for row in constraints:
                assert len(row) in (4, 5)
                k, a, b, c = row[:4]
                table.append(k*score+a*e+b*g+c*r+(row[4] if len(row) == 5 else 0)*t)
            table.extend(extra)
            if extended:
                table.append(200*score-734*e+113*g+122*r)
            if slabs:
                table.extend(mix)
            if split:
                assert len(table) == 694 and len(variants) == 40
                table.extend(Form(tuple(row)+(0, 0, 0)) for row in variants)
            if steep:
                table.append(200*score-744*e+138*g+145*r)
            if returns:
                assert len(table) == 735
                table.append(200*score-720*e+75*g+112*r)
                if burst:
                    table.append(200*score-742*e+1570*g-1340*r-1530*t)
                denom = 1-box[1][1]+box[3][0]+box[2][0]
                gain = max(0, 1-8*box[2][1]/denom) if denom else 0
                for z in (2, 4, 6, 7, 8, 10, 12, 16):
                    u = F(z, 32)
                    d = F(7, 4)-4*u+u*u
                    sheet = ((F(17, 4)-u*u)*(e-g)+(F(3, 2)+4*u-2*u*u)*r
                             +gain*(g-r-BASIS[20]))
                    table.append(score-sheet+d*r)
                    for a, b in PRICES[:2]:
                        scale = 10**9*d/(b-a)
                        combined = sheet+scale*(a*(e-g)-b*r)/10**9
                        table.append(score-combined/(1+scale))
                if squeeze:
                    assert len(table) == 761
                    for z in range(2, 9):
                        u = F(z, 32)
                        c = F(11, 4)-4*u+u*u
                        rate = min(c/2, (2*c-1)/3)
                        d = c-1-rate
                        sheet = ((F(17, 4)-u*u)*(e-g)+(F(3, 2)+4*u-2*u*u)*r
                                 +gain*(g-r-BASIS[20])-rate*(g-r-t+v))
                        if d < 0:
                            table.append(score-sheet)
                            continue
                        table.append(score-sheet+d*r)
                        for a, b in PRICES[:2]:
                            q = F(b-a, 10**9)
                            reduced = (q*sheet+d*(a*(e-g)-b*r)/10**9)/(q+d)
                            table.append(score-reduced)
                    assert len(table) == 778
                if paired:
                    hi, lo = box[2][1], box[2][0]
                    gh, ll = box[1][1]-box[3][0], box[0][0]+box[3][0]
                    upper0 = 5-gh/2-3*(lo+ll)/4-(57*ll-69*lo-12*gh)/(5876 if routes else 6156)
                    cap = F(7471 if prism else 7470, 10000)
                    if shared:
                        cap = F(14953, 20000) if mixed else F(14949, 20000) if routes else F(2989, 4000)
                    y0 = (271*(1-gh)+126*lo-cap*64*upper0)/81
                    y = min(hi, max(F(0), y0))
                    if shared:
                        y = min(hi, max(y, (2175*(1-gh)+1054*lo-512*cap*upper0)/833))
                    d2 = denom+max(0, lo+y0)
                    k2 = max(0, 1-(8*hi-4*y)/d2) if d2 > 0 else 0
                    d3 = denom-2*y
                    k3 = max(0, 1-12*(hi-y)/d3) if d3 > 0 else 0
                    deep = F(2674936, 10**6)*k3
                    six = F(457602, 10**5)*(e-g-r)
                    s = F(1, 8)
                    zig = ((F(17, 4)-s*s/2)*(e-g)+(2+s-s*s)*r
                           +(-F(1, 4)+3*s-s*s/2)*y*e)
                    w0 = F(3, 2)+s
                    table.append(score-(deep*zig+w0*six)/(deep+w0))
                    table.append(score-(F(17, 4)-s*s/2)*(e-g)-(F(9, 8)+2*s-5*s*s/4)*r)
                    for z in (2, 4, 5, 6, 7, 8):
                        u = F(z, 32)
                        d = F(7, 4)-4*u+u*u
                        sheet = ((F(17, 4)-u*u)*(e-g)+(F(3, 2)+4*u-2*u*u)*r
                                 +k2*(g-r-BASIS[20]))
                        rate = min((1+2*d)/3, (1+d)/2)
                        table.append(score-sheet+rate*(g-r-t+v)+(d-rate)*(r if d >= rate else y*e))
                        f = deep/(deep+F(1, 2))
                        mid = f*(sheet+r/2)+(1-f)*six
                        for a, b in PRICES[:2]:
                            for cost, base in ((f*(d+F(1, 2)), mid), (d, sheet)):
                                q = F(b-a, 10**9)
                                table.append(score-(q*base+cost*(a*(e-g)-b*r)/10**9)/(q+cost))
                    assert len(table) == 810
                    if coupled:
                        slab = 4311750*(e-g-r)
                        strip = 64148*(720*e-75*g-112*r)/200
                        table.append(score-(slab+strip)/10**6)
                    if prism:
                        core = (slab+strip)/10**6
                        u = F(5, 32)
                        j0 = F(9, 4)-4*u+u*u
                        skew = (543*(e-g)+270*r)/128
                        z0 = F(15, 128)
                        sheet = ((F(17, 4)-u*u)*(e-g)+(F(3, 2)+4*u-2*u*u)*r
                                 +k2*(g-r-BASIS[20]))
                        cost = (F(13, 8)*j0+z0/2)/(j0+z0)
                        joint = (j0*skew+z0*(sheet+r/2))/(j0+z0)
                        for i in range(1, 5):
                            t0 = F(i, 200)
                            if denom > 2*hi >= 2*t0 and denom-12*hi+10*t0 > 0:
                                c = F(246044, 100000)
                                derivative = c*12*(denom-2*hi)/(denom-2*t0)**2
                                slope0 = c*(1-12*(hi-t0)/(denom-2*t0))+t0*derivative
                                reduced = core-t0*t0*derivative*e
                                table.append(score-(cost*reduced+slope0*joint)/(cost+slope0))
                            else:
                                table.append(score-core)
                        prob = max(F(0), 1-9*(hi-y)/(denom-2*y)) if denom > 2*hi else F(0)
                        first = min(prob/4, prob*prob/2) if shared else min(2*prob/11, prob*prob/3)
                        extra6 = first*(g-r+y*e)
                        table.append(score-core-F(61511, 100000)*extra6)
                        table.append(score-six-F(668734, 10**6)*extra6)
                        assert len(table) == 817
                        if shared:
                            def extend(row, runs=0, streaks=0):
                                table.append(Form(tuple(row)+(runs, streaks)))

                            w = BASIS[20]
                            extend(0*e, 1, -1)
                            extend(r, -1, -1)
                            packs = (36*w-35*t)/1200
                            extend(table[734]/200-764*packs)
                            extend(table[735]/200-530*packs)
                            extend(score-(423*e-348*g+125*t-200*w)/100)
                            for i in (2, 3, 4):
                                s = F(i, 32)
                                base = (F(17, 4)-s*s/2)*(e-g)+(2+s-s*s)*r
                                extend(score-base, F(1, 4)-3*s+s*s/2, F(3, 2)+s)
                            for i in (3, 4, 5, 6):
                                u = F(i, 32)
                                base = (F(17, 4)-u*u)*(e-g)+(2+4*u-2*u*u)*r+k2*(g-r-w)
                                extend(score-base, F(9, 4)-4*u+u*u, F(1, 2))
                            d = max(0, box[1][0]-box[3][1]-hi)
                            dp = 9*(denom-2*hi)/(denom-2*y)**2 if prob else F(0)
                            premium = (d+y)*min(F(1, 4), prob)*dp
                            tail = (7*w-6*t)*prob**2/2
                            benefits = [(first*(g-r)-premium*y*e, first+premium, 0),
                                        (tail, 0, 2*prob),
                                        (tail+prob*(g-r-t), -prob, prob)]
                            for base, cy, cf in benefits:
                                for old_base, wt in [(core, F(61511, 100000)), (six, F(334367, 500000))]:
                                    extend(score-old_base-wt*base, -wt*cy, -wt*cf)
                            assert len(table) == 835
                            if routes:
                                extend(score-(453770*e-416600*g-435350*r)/100000)
                                extend(score-(452918*e-409000*g-427750*r)/100000)
                                extend(score-(720*e-75*g-300*(r-t+w))/200)
                                extend(score-(720*e-75*g-600*r+550*(g-r-t))/200)
                                assert len(table) == 839
            if broad:
                table.append(48*score-185*(e-g)-176*g+864*r)
            if ridge:
                u = 5*e-g/2-3*(r+BASIS[1]+v)/4-(57*(BASIS[1]+v)-69*r-12*g)/(5876 if routes else 6156)
                goal = score-F(numerator, 100000)*u
            remainder = SCALE*(goal+slope*(target*r-g))
        else:
            remainder = SCALE*(goal+slope*(t-target*BASIS[0]))
        if shared:
            remainder = Form(tuple(remainder)+(0, 0))
        if mixed:
            assert len(table) == 839
            remainder = Form(tuple(remainder)+(0,))
            if any(int(s.split(':')[0]) >= 839 for s in line.split()[1:]):
                from mixed_forms import append
                append(table, box, raw)
        for token in line.split()[1:]:
            j, coefficient = map(int, token.split(':'))
            assert 0 <= j < len(table) and coefficient > 0
            row = table[j]
            if shared and j < 817:
                row = Form(tuple(row)+(0, 0))
            if mixed and j < 839:
                row = Form(tuple(row)+(0,))
            assert len(row) == len(remainder) == 21+2*shared+mixed and all(isinstance(a, (int, F)) for a in row), (j, box, row)
            remainder -= coefficient*row
            entries += 1
        domain = box+old.LIMITS+[(0, 1)]*(3+2*shared)
        if mixed:
            domain.append((0, 10))
        value = remainder[0]+sum(min(l*x, h*x) for (l, h), x in zip(domain, remainder[1:], strict=True))
        assert value > 0, (count, box, value)
        best = min(best, value/SCALE)
    assert next(source, None) is None
    print(count, 'leaves, depth', depth, 'entries', entries, 'minimum', best, flush=True)
    return best
