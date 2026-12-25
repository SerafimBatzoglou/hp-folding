"""Check the certificate via point evaluations and center-to-side distances."""

from fractions import Fraction as F
from pathlib import Path

from diagonal_checks import residual
from remnant_checks import RATES

if not __debug__:
    raise RuntimeError('Use assertions')


def evaluate(point, box, weights, *, endcap=False, exchange=False, runtrade=False,
             lookahead=False, refined=False, contour=False, balance=None, midpoint=0,
             strips=None, consistency=False, coupled=False, linked=False, slabs=None,
             internal=False, mixtures=None, upstream=False, guarded=False, pair_groups=False,
             triple_rate=False, split_mass=None, raw_mass=0, require_raw=False):
    assert not guarded or upstream
    refined = refined or contour
    lookahead = lookahead or refined
    runtrade = runtrade or lookahead
    exchange = exchange or runtrade
    x, m, r, v, p, z, b, c, w, d, a, mixed, square, h, s, q, change = point
    tests = residual(16, point[:-1], box, (), return_tests=True)
    (low, high), (floor, cap), (little, many), (_, V), (bot, top) = box
    g, ell = m-v, x+v
    # Half the largest allowed difference of adjacent-pair rates.
    half = V/2
    if mixtures is not None:
        half = min(half, many/2, (high-bot)/3)
    pairs = max(F(0), bot-half)
    alpha = min(F(1, 2), high-pairs)
    least = max(0, low-top-min(half, top))
    average = max(0, low-top)
    triple = max(0, low-2*alpha, 2*pairs-high)
    rate_t = max(F(0), little-V)
    busy = max(floor-many, low+rate_t)
    safe = max(0, floor-many-alpha-V)
    if mixtures is not None:
        least = max(least, F(2, 3)*average)
        safe = max(safe, low)
    clear = max(0, 1-many-cap)
    single = F(5, 2)-alpha
    long = F(9, 2)-2*alpha-3*cap*alpha
    price = min(least*long, 9*pairs/2)
    cut = min(V, many)
    factor = (6-3*alpha*(1+cap))*safe/cap if cap else 0
    theta = min(1, factor)
    xi = max(0, min(2, factor)-1)

    anchor = pairs*rate_t
    forced = least*safe
    both = triple*busy+(pairs-triple)*rate_t
    slope = F(1, 2)*(triple*busy+(pairs-triple)*safe)
    bonus = least*(triple*floor+(pairs-triple)*rate_t)
    bonus += F(1, 4)*((both+anchor)*(both+forced)+2*both*forced)
    bonus += anchor*(forced+anchor/2)
    bonus += (2*p-x)*slope

    iso = r+x+(x-p)-g
    twice = 2*c/cap-v if cap else 0
    base = F(7, 2)+g+F(1, 2)*(5*b-14*z-4*c-9*w+3*square)
    base += ((3+theta)*d+(3-theta)*a)/2-xi*a+long*h+bonus
    if cap:
        base += clear*long*d/cap+price*(c/cap-max(0, V-little))
    for mode in range(5):
        score = base
        if mode in (1, 2):
            score += (9*pairs/2-price)*(twice if mode == 1 else iso)
        start = average if mode == 4 else least
        lead = slope+rate_t*single+(single*clear+xi*floor)*start
        if mode > 2:
            score += change*(F(9, 2)*bot-price)
            if clear:
                score += change*long*least**2
            if mode == 4:
                score -= (single*clear+xi*floor)*alpha*change/4
        if floor:
            supply = v-c/floor
            gain = long*least*supply
            if mode > 2:
                gain = long*(average*supply-cut*change/4)
            if mode == 4:
                gain += single*(max(0, low-2*top-cut)*supply-cut*change/2)
            score += (1-cap)*gain
        for n in range(1, 7):
            cost = lead/n
            for j in range(2, n+1):
                target = (clear*max(0, least-(j//2-1)*many) if j % 2
                          else max(0, floor-alpha-V-j*many))
                cost = min(cost, F(5, 2*(n+1-j))*target)
            length = n*(x-p)-p
            for excess in (length-n*v, length-n*r, length-n*c/floor if floor else 0):
                tests.append(q-score-cost*excess)
    runs = ell-p-(c/cap if cap else 0)
    for side in (8, 11, 14, 17, 22, 30):
        use = (1-ell)-12*runs
        tests.append(q-g-F(8, 3)+(5*side-17)*runs-F(5*(side-3), 6*side)*use)
    tests.append(c-floor*iso)
    for aa, bb, divisor in ((767, 2604, 163), (2494, 5865, 542), (313, 399, 71),
                            (24967, 40677, 5573), (27157, 49875, 6011)):
        tests.append(q+iso+(bb*(r-iso)-aa*(1-g-iso))/divisor)
    for num, den, cost, div in RATES:
        for adjustment in (0, iso, twice, change):
            tests.append(q-F(num, den)*(1-g-adjustment)+F(cost, div)*(r-adjustment))
    center = max(0, (low-bot+high-top)/2)
    tests.extend((v-change, r-change, 2*p-change,
                  d+center*(m*center+2*(b-z))+cap*V*change/4))
    assert len(tests) == 423
    goal = (20000*q-3687*(20-2*g-3*(r+ell)))/20000
    if endcap or exchange:
        added = single*clear
        if alpha:
            added += (slope+rate_t*single)/alpha
        mixed_price = (6-3*alpha*(1+cap))*safe-cap+added+F(5, 2)*clear
        all_long = min(5*(clear+safe), 9*clear)
        extra = min(floor+added, F(1, 2)*mixed_price, F(1, 2)*all_long)
        for mode in range(4):
            if not cap or extra <= 0:
                tests.append(tests[170])
                continue
            score = F(7, 2)+g-7*z-2*c+(5*b-9*w+3*square)/2+long*h+bonus
            score += 2*d+(long*clear+extra)*d/cap+price*(c/cap-max(0, V-little))
            if mode in (1, 2):
                score += (9*pairs/2-price)*(twice if mode == 1 else iso)
            if mode == 3:
                score += change*(F(9, 2)*bot-price+(long*least**2 if clear else 0))
            if floor:
                usable = least*(v-c/floor)
                if mode == 3:
                    usable = average*(v-c/floor)-cut*change/4
                score += (1-cap)*(single+long)*usable
            tests.append(q-score)
        goal = (16000*q-2951*(20-2*g-3*(r+ell)))/16000
        if exchange:
            def usable_singles(quantity):
                return 2*(max(0, quantity-alpha)+(1-cap)*min(alpha, max(0, quantity)))

            block = usable_singles(little-2*V)
            finish = (1-high)*usable_singles(floor-high-2*V)
            yy = 5*max(pairs if mixtures is not None else 0, floor-2*(many+alpha+V))
            triple_value = block+least*max(0, floor-rate_t)
            vacancies = (6-3*alpha-3*cap*alpha)*safe
            cutoff = min(extra, max(0, vacancies+F(5, 2)*clear-floor-cap))
            if runtrade:
                def rate(n):
                    # Each length i consumes (n+1-i)/n units of this rate.
                    fees = [yy*F(n, 2*(n-1)), F(5, 2)*clear*max(0, pairs/n-V)*F(n, n-2)]
                    if n == 4:
                        fees.append(10*max(0, floor-2*(2*many+alpha+V)))
                    return min(fees)
                rates = [(n, rate(n)) for n in (3, 4)]
            for mode in range(4):
                if extra <= 0 or not cap:
                    tests.extend([tests[170]]*(23 if runtrade else 9))
                    continue
                joint = finish
                if mode == 0:
                    joint += 9*pairs/2-max(price, 9*pairs*cap/2)
                value = tests[423+mode]-joint*c/cap-block*triple
                tests.extend((value, value-min(yy, triple_value)*(p/2-triple),
                              value-triple_value*(2*p-x-triple)))
                if runtrade:
                    for length, fee_limit in rates:
                        tests.append(value-min(triple_value, fee_limit)*(p-p/length-triple))
                for keep in (extra, cutoff):
                    fee = min(single*clear, floor+single*clear-keep,
                              vacancies-cap+single*clear+F(5, 2)*clear-2*keep)
                    lead = rate_t*single+slope+min(fee*alpha, fee*least)
                    allowance = min(yy, max(0, lead))
                    reduced = value+(extra-keep)*d/cap
                    for limit in (v, r, c/floor if floor else x):
                        tests.append(reduced-allowance*(2*x-3*p-2*limit)/2)
                        if runtrade:
                            for length, fee_limit in rates:
                                tests.append(reduced-min(allowance, fee_limit)*(x-p-limit-p/length))
            assert len(tests) == (519 if runtrade else 463)
            goal = q-F(2953 if runtrade else 2952, 4000)*(5-g/2-3*(r+ell)/4)
            if lookahead:
                tests.append(q-(205+9*g-(157 if refined else 161)*r)/60)
                goal = q-F(7385 if refined else 7384, 10000)*(5-g/2-3*(r+ell)/4)
                if contour:
                    tests.append(q+F(565088, 224827)*r-F(988904, 224827)*(1-g))
                    goal = q-3*(20-2*g-3*(r+ell))/16+33*(250*g-37)/2500
                    if balance is not None:
                        _, a, b, k, threshold, *interval = balance
                        tests.append(2*r+x-ell)
                        if triple_rate:
                            assert len(tests) == 522
                            tests.extend([v+2*r-m, ell-2*x, -p, q+r+(65*g-741)/200])
                        elif pair_groups:
                            assert len(tests) == 522
                            tests.extend([v+2*r-m, ell-2*x, -p, q+33*r/20-F(741, 200)])
                        if interval:
                            lower, upper = interval
                            tests.append((100*(m-v)-lower)/100)
                            tests.append((upper-100*(m-v))/100)
                        goal = (q-3*(20-2*g-3*(r+ell))/16
                                +(a*(m-v)+(k+b)*x+k*v-threshold)/100000)
                    if midpoint:
                        tests.extend((2*r-v, q-g-(709-274*g-82*r)/200))
                        goal = q-F(midpoint, 400000)*(20-2*g-3*r-3*ell)
                    if strips:
                        _, target, prices = strips
                        tests.append(2*r+x-ell)
                        for base, positive, groups in prices:
                            tests.append(q-g+(positive*g+groups*r-base)/200)
                        goal = q-F(target, 400000)*(20-2*g-3*r-3*ell)
                        if consistency:
                            goal += F(target, 850000000)*(57*x+69*(v-r)-12*m)
                        if coupled:
                            # c=mu*lambda and twice=2*c/cap-v when cap>0.
                            if cap:
                                tests.extend((r-change-twice, v-change-twice))
                            else:
                                tests.extend((v-change, r-change))
    if linked and any(i >= 532 for i, _ in weights):
        assert len(tests) == 532
        if cap and extra > 0:
            partner = c/cap
            floor_value = F(9, 2)*bot-price
            unused = F(9, 2)*pairs-price
            protection_pairs = triple
            if mixtures is not None:
                protection_pairs = pairs
                if clear:
                    floor_value += long*least**2
                    unused += long*least**2
            count = max(0, 2*bot-high)
            total = tests[426]+change*floor_value-block*triple-triple_value*(2*p-x-triple)
            protection = min(alpha, cut)*cap
            other = 2*(1-high)*(max(0, floor-high-2*V)*partner
                                 - protection*(x-p-partner))
            for i, amount in enumerate((change, twice+change, iso, partner)):
                def kept(payment):
                    if i < 2:
                        return amount*(floor_value-payment)
                    if i == 2:
                        return amount*(unused-payment)
                    return amount*min(unused-payment, F(9, 2)*pairs*(1-cap))

                for reward in (finish*partner, other):
                    plain = total-reward
                    tests.append(plain-kept(0))
                    if not count:
                        tests.extend([tests[-1]]*2)
                        continue
                    charged = plain+(many-block/2)*change
                    spend = min(unused, 2*count)
                    credit = min(F(5, 2)*min(alpha, protection_pairs), spend*cap,
                                 triple_value/(2-floor)) / alpha if alpha else F(0)
                    loss = cap*(x-p-partner)+block/2
                    product = average**2-V*change/4-alpha*partner
                    tests.append(charged-kept(spend)-spend*(r-v-loss)-credit*product)
                    spend = min(unused, 2*(1-cap)*count)
                    refund = spend*block/(2-2*cap) if cap < 1 else 0
                    tests.append(charged-kept(spend)+refund-spend*(r-v))
        else:
            tests.extend([tests[170]]*24)
        if cap:
            for gain, cost, scale in ((246015, 449680, 53002), (24024, 44044, 5175),
                                      (52360, 147070, 11093)):
                for omit in (iso, change, twice+change):
                    tests.append(q+(cost*(r-omit)-gain*(1-g-omit))/scale)
        else:
            tests.extend([tests[170]]*9)
        assert len(tests) == 565
    if slabs:
        rows, slope, offset = slabs
        goal += F(slope, 100000)*(m-v)-F(offset, 100000)
        if len(tests) == 565:
            for slope_num, cost_num, scale in rows:
                tests.append(q+F(slope_num, scale)*(m-v-1)+F(cost_num, scale)*r)
    if internal and any(i >= 566 for i, _ in weights):
        assert len(tests) == 566
        if cap and extra > 0:
            # Start from the basic linked rows, giving back their merger payments.
            common = min(unused, F(9, 2)*pairs*(1-cap))
            for i, quantity in enumerate((change, change+twice, iso, partner)):
                for k in (0, 3):
                    basic = tests[532+6*i+k]
                    if not count:
                        tests.extend([basic]*2)
                        continue
                    for fraction in (F(1), 1-cap):
                        fee = min(2*count*fraction, common)
                        value = basic+(many-block/2)*change+fee*(quantity-partner-r+v)
                        if fraction == 1:
                            guard = min(F(5, 2)*min(alpha, protection_pairs), fee*cap,
                                        triple_value/(2-floor))/alpha if alpha else F(0)
                            value += fee*(cap*(x-p-partner)+block/2)
                            value -= guard*(average**2-V*change/4-alpha*partner)
                        elif fraction:
                            value += fee*block/(2*fraction)
                        tests.append(value)
        else:
            tests.extend([tests[170]]*16)
        assert len(tests) == 582
    if mixtures is not None and any(i >= 582 for i, _ in weights):
        assert len(tests) == 582
        for positive_base, group_cost, positive_price in mixtures:
            tests.append(q+((positive_base-positive_price)*g+group_cost*r-positive_base)/30000)
        assert len(tests) == 587
        span = 2*x-2*p-3*change
        tests.extend((span, 2*c-change*floor, g-(r+x+change),
                      span-2*twice if cap else v-change))
        peak = high-bot
        pivot = center*(cap+floor)/2
        tests.extend((square+pivot*(pivot+2*(b-z)),
                      tests[422]+cap*(2*half-V)*change/4,
                      h+peak*(v-r)+(peak-x+p)*(many-box[3][0])))
        assert len(tests) == 594
    if require_raw or raw_mass:
        assert guarded and cap and extra > 0 and clear > many
    if guarded and cap and extra > 0:
        lo = box[3][0]
        safe1 = max(0, least-cut, floor-2*V-high-many)
        guard = lo+pairs+floor*(lo+least)
        unit = (1-cap)*safe1+lo*(1+floor)
        miss = change+2*c/cap-v
        side = max(0, clear-many)
        bonus = F(0)
        if 10*bot > 7*high:
            core = bot+lo+floor*(average+lo)
            price = max(0, floor*(1-alpha-V)-many-top-half-V)
            paired = core*p-(1-floor)*half*change/2+price*(2*p-x)
            paired += 2*c*guard/cap
        else:
            paired = (low+lo+floor*(average+lo))*p
            paired -= (1-floor)*(many*p-bot*miss)
            if 2*bot > high:
                paired += least*(1-cap)*(2*p-x)
            end = min(t+lo+2*floor*(lo+2*(low-t)-cut) for t in (top, bot))
            paired += (lo+max(0, end))*c/cap-abs(1-4*floor)*cut*change/4
            constant = 3*guard*(2*bot+lo)/4+(unit+floor*pairs)*max(0, average-cut)
            bonus = 4*side*constant*miss
        short = (unit+floor*bot)*(x-p-c/floor)-floor*cut*change/4 if floor else 0
        if split_mass is not None:
            # Extra copies are folded into their original rows for the
            # preceding calculations. Correct their common payment here.
            uncond = 3*guard*bot/2+(unit+floor*pairs)*max(0, average-cut)
            conditional = uncond+3*guard*lo/4
            if 10*bot > 7*high:
                reserve = floor*(1-alpha-V)-many-top-half-V
                span = 2*bot-high
                first = span*change if reserve >= 0 else 0
                second = span*(miss+min(0, reserve))
            else:
                first = (1-floor)*bot*(change-miss)
                second = 0
            unit1 = side**2*F(3, 2)*first+4*side*uncond*change
            unit2 = side**2*F(3, 2)*second+4*side*conditional*miss
            bonus = unit1
            goal += F(split_mass, 10**10)*(unit2-unit1)
        benefit = side**2*(3*paired/2+short)+bonus
        if raw_mass:
            goal -= F(raw_mass, 10**10)*benefit
        for i in {index for index, _ in weights}:
            if 423 <= i < 519 or 532 <= i < 556 or 566 <= i < 582:
                tests[i] -= benefit
    elif upstream and cap and extra > 0:
        low_v = box[3][0]
        free3 = max(0, clear-many)
        rate = p*(low_v+bot)+c*(low_v+pairs)/cap-half*change/2
        if high < 2*bot:
            rate += (2*p-x)*max(0, floor-many-(top+half+V))
        discount = F(3, 2)*rate
        if floor and least >= cut:
            target = max(least-cut, floor-high-many-2*V)
            discount += (target*(1-cap)+floor*(low_v+pairs))*(x-p-c/floor)
        for i in {index for index, _ in weights}:
            if 423 <= i < 519 or 532 <= i < 556 or 566 <= i < 582:
                tests[i] -= discount*free3**2
    assert all(isinstance(tests[i], (int, F)) for i, _ in weights)
    return goal-sum(F(coef, 10**10)*tests[i] for i, coef in weights)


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
    assert not guarded or upstream
    assert not upstream or mixtures is not None
    if mixtures is not None:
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
        name = balance[0]
        contour = True
    if midpoint:
        name = 'midpoint_dual.txt'
        contour = True
    if strips:
        name = strips[0]
        contour = True
    lines = iter(Path(__file__).with_name(name).read_text().splitlines())
    leaves = 0

    def visit(box):
        nonlocal leaves
        (x, X), (m, M), (r, R), (v, V), (p, P) = box
        for _ in range(2):
            X = min(X, M-v-max(r, v))
            x = max(x, p)
            m = max(m, x+v+max(r, v))
            R = min(R, M-x-v, 1-m+V)
            V = min(V, (M-x)/2, M-x-r)
            P = min(P, X)
        box = [(x, X), (m, M), (r, R), (v, V), (p, P)]
        assert all(i <= j for i, j in box)
        line = next(lines)
        if not line.startswith('!'):
            i = 'xmrvp'.index(line)
            lo, hi = box[i]
            mid = (lo+hi)/2
            return min(visit(box[:i]+[interval]+box[i+1:]) for interval in ((lo, mid), (mid, hi)))
        leaves += 1
        weights = [tuple(map(int, token.split(':'))) for token in line.split()[1:]]
        assert all(i >= 0 and t > 0 for i, t in weights)
        full = box+[(F(0), F(1))]*9+[(F(0), F(10))]*2+[(F(0), F(1))]
        center = [(lo+hi)/2 for lo, hi in full]
        def point_value(vector):
            return evaluate(vector, box, weights, endcap=endcap, exchange=exchange,
                            runtrade=runtrade, lookahead=lookahead, refined=refined,
                            contour=contour, balance=balance, midpoint=midpoint,
                            strips=strips, consistency=consistency, coupled=coupled,
                            linked=linked, slabs=slabs, internal=internal, mixtures=mixtures,
                            upstream=upstream, guarded=guarded, pair_groups=pair_groups,
                            triple_rate=triple_rate)

        value = point_value(center)
        left = value
        for i, (lo, hi) in enumerate(full):
            test = center.copy()
            test[i] = hi
            left -= abs(point_value(test)-value)
        assert left > 0, (leaves, box, left)
        return left

    bound = visit([(F(0), F(1))]*5)
    assert next(lines, None) is None
    print('Independent minima over', leaves, 'boxes', bound, flush=True)
    return bound


if __name__ == '__main__':
    check()
