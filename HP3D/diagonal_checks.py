"""Independent coordinate and rational checks for DIAGONAL.md. Standard library."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random

import diagonal
import diagonal_ratio
import slide
from patterns import fcc
from slide_checks import edges, neighbors, reference, sample
from walk_checks import audit

if not __debug__:
    raise RuntimeError('Use assertions')


def check_counts():
    count = 0
    for n in range(1, 11):
        for gs in product(range(3), repeat=n):
            g = sum(i > 0 for i in gs)
            l = gs.count(2)
            r = sum(i > 0 and (not k or not gs[k-1]) for k, i in enumerate(gs))
            for parity, (masks, _) in enumerate(diagonal.masks(gs)):
                a = 1-2*parity
                d, active = reference(gs, parity)
                p = sum(i+a in d for i in d)
                v = l-len(d)
                matched = {i+a for i in d if 0 <= i+a < n and gs[i+a] == 2 and i+a not in d}
                assert all(0 <= j+a < n and gs[j+a] == 0 for j in matched)
                assert len(matched) <= min(v, r, len(d)-p)
                ends = int(0 in d)+int(n-1 in d)
                assert 2*len(d)-p+r <= g+v+ends
                assert len(d)-p <= g-l+r
                assert sum(masks[6]) >= len(d)-2*p-len(matched)-1
                assert sum(masks[4]) == p+len(matched)
                t = {j for j in range(n) if gs[j] == 1 and j-a not in active}
                assert len(t) >= r-v-1
                assert {j for j in range(n) if masks[8][j]} == active-t
            count += 1
    print('Ternary words', count, flush=True)


def physical(gs, w, t, off, data, ref, stats):
    # Reconstruct the entire set of misses and changes from physical slots.
    pts, (slots, spare, pairs), routes = diagonal.plan(gs, w, t, off, data)
    point, gap = {}, {}
    for i, (s, v) in enumerate(zip(pts, pts[1:])):
        if s[1:] != v[1:]:
            continue
        y, z = s[1:]
        x = max(s[0], v[0])-y
        point[i] = (x, y, z)
        gap[x, y, z] = i

    hits, forced, singles, changed = set(), set(), set(), set()
    cost = 0
    for i, (x, y, z) in point.items():
        step = 1-2*y
        target = gap.get((x, y, z+step))
        if not t+2 <= x <= w-t-3 or target is None:
            continue
        d = ref[z % 2][0]
        m = ref[1-z % 2][1]
        if i in d and target in m:
            hits.add(i)
            single = gs[gap[x+step, y, z]] == 1
            cost += 14 if single else 18
            if gap[x-step, y, z] in d:
                continue
            if gs[target] == 1 and gap[x-step, y, z+step] not in m:
                changed.add(i)
                cost -= 14 if single else 9
                stats['single' if single else 'long'] += 1
            else:
                forced.add(i)
                if single:
                    singles.add(i)
    assert set(routes) == changed
    assert all(i-point[i][2] % 2 in pairs for i in forced)
    before = sum(i+1 in hits and point[i][1:] == point[i+1][1:] for i in hits)
    cost -= 9*before
    for i in changed:
        x, y, z = point[i]
        if gap[x+1-2*y, y, z] in hits:
            stats['repaired streak'] += 1

    # Use cubic neighbors of the deleted stations. Each edge has two ends.
    deleted = {fcc(point[i]): i for i in forced}
    for i in forced:
        x, y, z = point[i]
        for site in neighbors(point[i]):
            j = deleted.get(site)
            if j is None or i >= j:
                continue
            x1, y1, z1 = point[j]
            if y != y1:
                cost -= 2
            elif x == x1:
                cost -= 2+2*int(i in singles and j in singles)
            elif z != z1:
                source, target = (i, j) if z1 == z+1-2*y else (j, i)
                if source in singles:
                    if target in singles:
                        stats['diagonal moved'] += 1
                        assert fcc(slots[target+(-1)**point[target][2]]) in set(
                            neighbors(slots[source+(-1)**point[source][2]]))
                    else:
                        stats['diagonal deleted'] += 1
                    cost -= 2

    encoded = sum(c for c, factors in diagonal.terms(w, t, len(off)//2)
                  if all(data[a//2 % 2][0][k][i+off[a]] for a, k, i in factors))
    assert cost == encoded
    missed = {i for i in slots if gs[i] > 1 and i not in spare}
    assert hits <= missed
    ell, tail = len(gs) % 13, 17
    word = 'P'*ell+'H'+''.join('P'*v+'H' for v in gs)+'P'*tail
    path = slide.build(ell, gs, tail, pts, (slots, spare, pairs), routes)
    value = audit(word, path)
    assert 2*(edges(pts)-gs.count(0)-value) <= cost+18*len(missed-hits)
    stats.update(walks=1, residues=len(word), changed=len(changed), hits=len(hits))
    return cost


def geometry():
    rng = Random(5442)
    stats = Counter()
    for j in range(320):
        t = rng.randint(1, 6)
        w = rng.randint(2*t+6, 41)
        N = rng.randint(2, 9)
        m = 2*N*w+rng.randrange(2*w)
        gs = sample(rng, m, j)
        if j % 2:
            gs = [rng.choice([0, 1, 0, 1, 1, 2, 7, 2, 15]) for _ in range(m-1)]
        data = diagonal.masks(gs)
        ref = [reference(gs, p) for p in (0, 1)]
        for off in ([rng.randrange(t) for _ in range(2*N)],
                    slide.choose(data, w, t, N, diagonal.terms)):
            physical(gs, w, t, off, data, ref, stats)
    for j in range(16):
        w, t, N = 14, 2, 3
        gs = [rng.choice([0, 0, 1, 1, 2, 3, 7]) for _ in range(2*w*N-1)]
        data = diagonal.masks(gs)
        ref = [reference(gs, p) for p in (0, 1)]
        costs = {off: physical(gs, w, t, off, data, ref, stats)
                 for off in product(range(t), repeat=2*N)}
        best = tuple(slide.choose(data, w, t, N, diagonal.terms))
        assert costs[best]*len(costs) <= sum(costs.values())
        for a in range(2*N):
            assert best[a] == min(range(t), key=lambda i: sum(
                v for off, v in costs.items() if off[:a] == best[:a] and off[a] == i))
    assert min(stats[k] for k in ['single', 'long', 'diagonal moved', 'diagonal deleted',
                                   'repaired streak']) > 0
    print('Physical checks', dict(stats), flush=True)
    for h in (0, 17, 48, 128, 259):
        s = 'P'*5+('H' if h else '')+''.join('P'*g+'H' for g in sample(rng, h, 2))+'PP'
        path = diagonal.solve(s)
        assert audit(s, path) == diagonal.score(s, path)
    print('Whole solver tests', 5, flush=True)

def residual(job, point, box, weights, *, return_tests=False):
    streak = job == 16
    span = 15 <= job <= 16
    vacancy = 14 <= job <= 16
    trio = 13 <= job <= 16
    shelf = 12 <= job <= 16
    release = 11 <= job <= 16
    duet = 10 <= job <= 16
    if duet:
        job = 8
    x, m, r, v, p, z, b, c, w, d, f, a, t, h, s, q = point
    g = m-v
    ell = x+v
    tests = [m-v-r-x, m-x-2*v, x-p, 1+v-m-r, m+p-r-2*x,
             m+p+r-2*x-2*v, z-b-c]
    for i, j, prod, both in [(0, 1, z, True), (4, 1, b, True), (4, 2, w, True),
                             (3, 1, c, False), (2, 1, c, False)]:
        lo, hi = box[i]
        u, k = box[j]
        left, right = point[i], point[j]
        err = prod-left*right
        if both:
            tests += [(left-lo)*(right-u)+err, (hi-left)*(k-right)+err]
        tests += [(left-lo)*(k-right)-err, (hi-left)*(right-u)-err]
    low, high = box[0]
    center = (low+high)/2
    for credit, loss in [(d, 2*b), (f, 2*(2*b+c)), (a, 3*b+c)]:
        tests += [credit+center*(center*m-2*z)+high*loss, credit+low*(loss-z)]
    tests += [t+(n/200)*(n/200-2*z+2*b) for n in map(F, (10, 20, 25, 30, 40))]
    tests += [h+max(0, low-box[4][1])*(v-r),
              h+max(0, box[2][0]-box[3][1])*(p-x), h+w+high*v-low*r]
    tests += [s-(F(363, 100)-109*g/200-61*r/100), s-(49+6*g)/15+3*r,
              s-(10+g)/3+11*r/3, q-F(35, 12)-g+3*x/4]
    busy = m+r+x-v/2
    n = (1+x+busy)/2
    for u, k in ((430, 55), (300, 90), (460, 68)):
        corr = ((4*u+k)*busy+(u+7*k)*x)/1000-(4*u*u+2*u*k+7*k*k)*n/2000000
        base = 4-6*x-v/2+corr-2*busy+n/2
        tests += [q-base+2*r, q-base+g-x]
    tests += [q-4+2*r+6*x+v, q-4+(35*g+36*r+36*v+283*x)/53]
    for k in (20, 10, 5):
        tests.append(q-F(7, 2)-g+9*x/2-7*((2*k+1)*x-1)/(2*(k+1)**2))
    rate = (9-min(F(6), 10*high))/2
    tests.append(q-F(7, 2)-g+7*z+2*c-(5*b-9*w)/2-d-f-a-3*t/2-rate*h)
    assert len(tests) == 53
    opt = (20-2*g-3*(r+x+v))/4
    objective = ((7500*s+2500*q-7305*opt)/10000 if job == 0
                 else (20000*q-15000*opt+63000*x-2961)/20000)
    if job >= 2:
        tests.append(q-s)
        objective = (4000*q-731*(20-2*g-3*(r+ell)))/4000
    if job in (3, 4, 5, 6, 7, 8, 9):
        u, U = box[1]
        j = 2*c/U-v if U else F(0)
        tests += [2*(100*s-345+20*g+21*r), 4*(50*s-185+48*g+24*r),
                  3*s-10-g+11*r-9*j, 15*s-49-6*g+45*r-36*j]
        R, V, P = (box[i][1] for i in (2, 3, 4))
        delta = max(F(0), box[2][0]-V)
        original = tests[52]+rate*h
        after = original-(9-high*(4+6*U))*h/2
        multiplier = F(5, 2)-high
        tests += [after-multiplier*max(0, low-min(R, V)-2*P)*(r-v),
                  after-multiplier*delta*(x-v-2*p),
                  after-multiplier*delta*(x-r-2*p),
                  after-multiplier*delta*(x-c/u-2*p) if u else after]
        assert len(tests) == 62
        objective = ((10000*q-7331*opt)/10000 if job == 3
                     else (5000*q-3750*opt+16000*x-756)/5000)
        if job in (5, 6, 7, 8, 9):
            # Read the expanded score inequalities in SIX in order.
            for denom, base, positives, groups, bonus in (
                    (6, 20, 2, 19, 15), (15, 52, 3, 74, 62), (9, 32, 1, 59, 51),
                    (15, 54, 1, 112, 98), (15, 49, 6, 37, 28), (96, 311, 41, 216, 161),
                    (3, 11, 0, 29, 26), (30, 111, -1, 327, 296), (15, 56, -1, 182, 166)):
                line = denom*s - (base+positives*g-groups*r)
                tests += [line, line-bonus*j]
            objective = (2000*q-1467*opt)/2000
            if job in (6, 7, 8, 9):
                assert len(tests) == 80
                hh = max(0, 1-R-U)
                charge = (9-min(6, high*(4+6*U)))*d+(5-2*high)*a
                for line in tests[58:62]:
                    tests.append(line-hh*charge/(2*U) if U else line)
                center_x = (low+high)/2
                center_p = sum(box[4])/2
                base = max(0, center_x-center_p)
                part = max(0, center_x-2*center_p-V/2)
                loss = U*V*v/4
                tests.append(d+base*(base*m+2*b-2*z)+loss)
                tests.append(f+part*(part*m+4*b+2*c-2*z)+9*loss)
                tests.append(a+max(0, low-P)*(c+2*b-z)+2*loss+V*c/2)
                objective = ((5000*q-3671*opt)/5000 if job == 6 else
                             (500*q-375*opt+1600*x-76)/500)
                if job in (8, 9):
                    # Evaluate the tangent on the shortened gap list.
                    for i, k in ((290, 90), (380, 80), (220, 60), (450, 90)):
                        for deleted in (p+(c/U if U else 0), x-(g-ell)):
                            size = 1-deleted
                            pos, un = g-deleted, x-deleted
                            singles = pos+r+un+v/2
                            cols = (size+un+singles)/2
                            credit = ((4*i+k)*singles+(i+7*k)*un)/1000
                            credit -= (4*i*i+2*i*k+7*k*k)*cols/2000000
                            raw = 4*size+pos-6*un-2*singles+cols/2+credit
                            for cost in (pos+2*r, 2*pos-un):
                                tests.append(q-raw+cost+v/2)
                    tests.append(c+box[1][0]*(g-ell-x+p))
                    assert len(tests) == 104
                    objective = ((2000*q-1471*opt)/2000 if job == 8 else
                                 (200*q-150*opt+580*x-29)/200)
    if duet:
        lower_p, upper_p = box[4]
        least = max(0, low-upper_p-V/2)
        most = min(high-max(0, lower_p-V/2), F(1, 2))
        first = (9-(4+6*U)*most)/2
        extra = (5-2*most)/2
        free = max(0, 1-U-R)
        pair = max(0, 5*u-10*R-5*most)
        coeff = min(pair, extra*delta+(u+free*extra)*least)
        base = F(7, 2)+g-7*z-2*c+(5*b-9*w)/2+d+f+3*t/2+first*h
        if U:
            base += first*free*d/U
        for upper in (v, r, c/u if u else x-3*p/2):
            tests.append(q-base-coeff*(x-3*p/2-upper))
        base += a*(1+extra*free/U) if U else a
        tests.append(q-base-extra*(r-v)*max(0, low-min(R, V)-2*P))
        for upper in (v, r, c/u if u else x-2*p):
            tests.append(q-base-extra*delta*(x-2*p-upper))
        assert len(tests) == 111
        objective = (125*q-92*opt)/125
        if release:
            upper_pair = upper_p+min(upper_p, V/2)
            start = max(0, low-upper_pair)
            single = max(0, low-2*upper_pair)
            if u:
                excess = max(0, single-2*min(V, R))
                common = first*start*(u*v-c)
                gain1 = (common+extra*excess*(u*v-c))*(1-U)/u
                gain2 = (common+extra*(single*(u*v-c)-2*V*c))*(1-U)/u
            else:
                gain1 = gain2 = 0
            for line in tests[107:111]:
                tests += [line-gain1, line-gain2]
            objective = (5000*q-3750*opt+14000*x-714)/5000
            if shelf:
                for k, beta in enumerate((42, 99, 164, 245, 345, 486, 651), start=2):
                    tests.append(q+((beta-12*k+3)*r-(10*k-3)*(1-g))/(2*k))
                objective = (800*q-589*opt)/800
                if trio:
                    pair_cost = F(5, 4)*max(0, u-2*R-most)
                    tail_cost = F(5, 2)*free*max(0, start-min(R, V))
                    unit = min((start*u+extra*(start*free+delta))/3, pair_cost, tail_cost)
                    for amount in (3*(x-v)-4*p, 3*(x-r)-4*p, 3*x-4*p-3*c/u if u else 0):
                        tests.append(q-base+a*(1+extra*free/U if U else 1)-unit*amount)
                    pair_rate = F(9, 4)*max(0, 2*lower_p-V)
                    saving = min(start*first, pair_rate)*(c/U+min(0, box[2][0]-V)) if U else 0
                    for i in (*range(104, 119), 126, 127, 128):
                        tests.append(tests[i]-saving)
                    objective = (2000*q-1473*opt)/2000
                    if vacancy:
                        paid = max(0, u-R-most-V)*(6-3*most*(1+U))
                        mix = min(F(1), paid/U) if U else 0
                        base = (F(7, 2)+g-7*z-2*c+(5*b-9*w)/2+d+(1-mix)*f
                                +3*t/2+first*h+saving)
                        if U:
                            base += first*free*d/U
                        if u:
                            base += first*(1-U)*start*(v-c/u)
                        price = (1+mix)*u*start+extra*(start*free+delta)
                        for j in range(1, 7):
                            coeff = price/j
                            for size in range(2, j+1):
                                if size in (2, 4, 6):
                                    count = max(0, u-most-V-size*R)
                                else:
                                    count = free*max(0, start-min(R, V)-(R if size == 5 else 0))
                                coeff = min(coeff, F(5, 2*(j+1-size))*count)
                            common = j*x-(j+1)*p
                            for amount in (common-j*v, common-j*r, common-j*c/u if u else 0):
                                tests.append(q-base-coeff*amount)
                        objective = (4000*q-2947*opt)/4000
                        if span:
                            choices = ((767, 2604, 163), (2494, 5865, 542),
                                       (313, 399, 71), (24967, 40677, 5573),
                                       (27157, 49875, 6011))
                            for a0, b0, div in choices:
                                tests.append(q+(b0*r-a0*(1-g))/div)
                            cost = extra*(start*free+delta)
                            for j in range(1, 7):
                                unit = cost/j
                                for length in range(2, j+1):
                                    if length % 2 == 0:
                                        count = u-most-V-length*R
                                    else:
                                        count = free*(start-min(R, V)-(length//2-1)*R)
                                    unit = min(unit, F(5, 2)*max(0, count)/(j-length+1))
                                value = j*(x-p)-p
                                for loss in (j*v, j*r, j*c/u if u else value):
                                    tests.append(q-base-(d+f+mix*(d+f))/2-unit*(value-loss))
                            isolated = 2*c/U-v if U else 0
                            for a0, b0, div in choices:
                                tests.append(q+(b0*(r-isolated)-a0*(1-g-isolated))/div+isolated)
                            add = isolated*max(0, pair_rate-first*start)
                            tests += [line-add for line in tests[170:188]]
                            for width in (6, 8, 10, 12, 14, 16):
                                runs = ell-p-(c/U if U else 0)
                                inside = 1-ell-(2*width+4)*runs
                                excess = F(9*width-5, 2*width)-F(11, 3)
                                tests.append(q-g-F(8, 3)-excess*inside+(5*width-15)*runs)
                            assert len(tests) == 217
                            objective = (1000*q-737*opt)/1000
                            if streak:
                                dd = max(0, lower_p-V/2)
                                triple = max(0, low-2*most, 2*dd-high)
                                average = max(triple, 2*lower_p-high)
                                wall, good = max(0, u-R), max(0, u-R-most-V)
                                target = triple*wall+(dd-triple)*good
                                credit = F(average*target*(2+wall), 4)
                                tests += [line-credit for line in tests[170:188]+tests[193:211]]
                                over = min(1, max(0, paid/U-1)) if U else 0
                                core = base+(d+f)*(1+mix)/2+credit-over*f
                                for plus in (0, add):
                                    for length in range(1, 7):
                                        unit = (cost+over*u*start)/length
                                        for j in range(2, length+1):
                                            count = (free*(start-min(R, V)-(j//2-1)*R)
                                                     if j % 2 else u-most-V-j*R)
                                            unit = min(unit, F(5, 2)*max(0, count)/(length-j+1))
                                        value = length*x-(length+1)*p
                                        for loss in (length*v, length*r, length*c/u if u else value):
                                            tests.append(q-core-plus-unit*(value-loss))
                                assert len(tests) == 289
                                objective = (10000*q-7372*opt)/10000
    if return_tests:
        return tests
    assert all(isinstance(tests[i], (F, int)) for i, _ in weights)
    return objective-sum(F(a, 10**10)*tests[i] for i, a in weights)


def second(job):
    filename = {2: 'ports_dual.txt', 3: 'tariff_dual.txt',
                4: 'tariff_match.txt', 5: 'six_dual.txt', 6: 'lift_dual.txt',
                7: 'lift_match.txt', 8: 'contract_dual.txt',
                9: 'contract_match.txt', 10: 'duet_dual.txt',
                11: 'release_match.txt', 12: 'shelf_dual.txt',
                13: 'trio_dual.txt', 14: 'vacancy_dual.txt',
                15: 'span_dual.txt', 16: 'streak_dual.txt'}.get(job, f'diagonal_{job}.txt')
    source = Path(__file__).with_name(filename).read_text().splitlines()
    count = 0
    least = 1

    def visit(box):
        nonlocal count, least
        (a, A), (u, U), (r, R), (v, V), (p, P) = box
        for _ in range(2):
            A = min(A, U-v-max(r, v))
            a = max(p, a)
            u = max(u, a+v+max(r, v))
            R = min(R, U-a-v, 1-u+V)
            V = min(V, (U-a)/2, U-r-a)
            P = min(A, P)
        box = [(a, A), (u, U), (r, R), (v, V), (p, P)]
        assert all(x <= y for x, y in box)
        line = source[count]
        count += 1
        if not line.startswith('!'):
            j = 'xmrvp'.index(line)
            x, y = box[j]
            mid = (x+y)/2
            visit(box[:j]+[(x, mid)]+box[j+1:])
            visit(box[:j]+[(mid, y)]+box[j+1:])
            return
        weights = [tuple(map(int, item.split(':'))) for item in line.split()[1:]]
        assert all(i >= 0 and n > 0 for i, n in weights)
        full = box+[(F(0), F(1))]*9+[(F(0), F(10))]*2
        # Evaluate the affine expression at the box center and the endpoints
        # along each coordinate. Subtract its full possible downward change.
        mid = [(bot+top)/2 for bot, top in full]
        center = residual(job, mid, box, weights)
        result = center
        for i, (bot, top) in enumerate(full):
            y = mid.copy()
            y[i] = bot
            result -= abs(residual(job, y, box, weights)-center)
        assert result > 0
        least = min(least, result)

    visit([(F(0), F(1))]*5)
    assert count == len(source)
    return least


if __name__ == '__main__':
    for job in (0, 1):
        assert second(job) == diagonal_ratio.check(job)
    print('Independent exact check agrees', flush=True)
    check_counts()
    geometry()
