"""Scalar replay at box centers and side centers. No affine-form arithmetic."""

from fractions import Fraction as F
from pathlib import Path

from directional_checks import OPTIONS, RATES
from forced_replay import evaluate

if not __debug__:
    raise RuntimeError('Use assertions')

FACETS = [row for row in (list(map(int, line.split())) for line in
          Path(__file__).with_name('triple_facets.txt').read_text().splitlines()) if row[6] <= 0]


def check(path, slope, target, *, mean=False, prices=(), constraints=(), numerator=75000,
          isolated=False, ridge=False, broad=False, extended=False, slabs=0, split=False,
          steep=False, returns=False, burst=False, squeeze=False, odd=False, paired=False,
          coupled=False, prism=False, shared=False, routes=False, mixed=False):
    assert not mixed or routes
    assert not routes or shared
    assert not shared or prism
    assert not prism or coupled
    assert not coupled or (paired and not broad)
    threshold = 74765 if mixed else 74745 if routes else 74725 if shared else 74710 if prism else 74700
    assert not paired or (odd and ridge and numerator < threshold)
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
    lower = []
    if isolated:
        for line in Path(__file__).with_name('isolated_facets.txt').read_text().splitlines():
            row = tuple(map(int, line.split()))
            if row[10] > 0 and row[6] <= 0:
                lower.append(row)
        assert len(lower) == 15
    options = dict(OPTIONS, contour=True, strips=(str(path), numerator, RATES),
                   guarded=True, upstream=True)
    lines = iter(Path(path).read_text().splitlines())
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
        assert all(lo <= hi for lo, hi in box)
        line = next(lines)
        if not line.startswith('!'):
            assert len(line) == 1
            i = 'xmrvp'.index(line)
            lo, hi = box[i]
            mid = (lo+hi)/2
            return min(visit(box[:i]+[part]+box[i+1:]) for part in ((lo, mid), (mid, hi)))
        leaves += 1
        weights = [tuple(map(int, token.split(':'))) for token in line.split()[1:]]
        limit = 647+len(prices)+len(constraints)+len(lower)+extended+broad if mean else 640
        limit += {0: 0, 1: 1, 3: 31}[slabs]
        count = limit+40*split+steep+25*returns+burst+17*squeeze+32*paired+coupled+6*prism+18*shared
        count += 4*routes+202*mixed
        assert all(0 <= i < count and w > 0
                   for i, w in weights)
        if paired:
            mass = 1-M+v+r
            cap = 5-(M-v)/2-3*(r+x+v)/4+(12*M-69*v-57*x+69*r)/(5876 if routes else 6156)
            rate = F(7471, 10000) if prism else F(747, 1000)
            if shared:
                rate = F(74765 if mixed else 74745 if routes else 74725, 100000)
            floor0 = (F(271, 64)*(mass-r)+F(63, 32)*r-rate*cap)*64/81
            floor_y = min(max(floor0, F(0)), R)
            if shared:
                skew = (2175*mass-1121*r)/512
                floor_y = min(R, max(floor_y, (skew-rate*cap)*512/833))
            space = mass+max(0, r+floor0)
            free = (space-8*R+4*floor_y)/space if space > 8*R-4*floor_y else F(0)
            gap = mass-2*floor_y
            bonus = F(668734, 250000)*max(0, gap-12*(R-floor_y))/gap if gap > 0 else F(0)
            n0 = mass
        inherited = [(i, w) for i, w in weights if i < 594]
        new = [(i, w) for i, w in weights if 594 <= i < limit]
        if split:
            assert limit == 694
            mass = 0
            raw_mass = 0
            additions = []
            for i, w in weights:
                if mixed and i >= 839:
                    if 857 <= i < 993:
                        original = i-434 if i < 953 else i-421 if i < 977 else i-411
                        inherited.append((original, w))
                        raw_mass += w
                    else:
                        additions.append((i, w))
                elif steep and i >= 734:
                    new.append((i, w))
                elif i >= limit:
                    inherited.append((i-162 if i < 718 else i-152, w))
                    mass += w
            options['split_mass'] = mass
        full = box+[(F(0), F(1))]*9+[(F(0), F(10))]*2+[(F(0), F(1))]*(4+2*shared)
        if mixed:
            from mixed_replay import price_at
            options.update(raw_mass=raw_mass, require_raw=any(i >= 993 for i, w in additions))
            full.append((F(0), F(10)))
        if shared:
            dmin = max(0, m-V-R)
            prob = max(F(0), n0+7*floor_y-9*R)/gap if n0 > 2*R else F(0)
            tangent = min(4*prob, 1)*9*(n0-2*R)/(4*gap**2) if prob else F(0)

        def value(z):
            x, mu, r, v, p = z[:5]
            V, score, delta, lam, triples, quads = z[7], *z[15:20]
            g = mu-v
            adjustment = target*r+v-mu if mean else triples-target
            rem = evaluate(z[:17], box, inherited, **options)+slope*adjustment
            if mixed:
                if raw_mass:
                    rem += F(raw_mass, 10**10)*z[22]
                for i, w in additions:
                    extra = price_at(i, z, box)
                    assert isinstance(extra, (int, F))
                    rem -= F(w, 10**10)*extra
                assert isinstance(rem, (int, F))
            if ridge:
                rem += F(numerator, 100000)*(F(1, 5876 if routes else 6156)-F(1, 8500))*(57*x+69*(v-r)-12*mu)
            for j, coeff in new:
                if j == 594:
                    price = score-F(1101155653, 250000000)*(1-g)+F(442490177, 250000000)*r
                elif j == 595:
                    price = score+r+F(13, 40)*g+F(5, 4)*triples-F(741, 200)
                elif j == 596:
                    price = score-F(704-31*g-148*r-140*(g-r-triples), 200)
                elif j < 638:
                    data = (1, g, r, x, v, 2*p, delta, 2*lam, triples, quads)
                    price = sum(a*b for a, b in zip(data, FACETS[j-597], strict=True))
                elif j == 638:
                    price = V-m*lam
                elif j == 639:
                    price = M*lam-V
                elif j < 646:
                    a = (174, 176, 178, 180, 183, 185)[j-640]
                    loss = (384, 442, 508, 585, 761, 945)[j-640]
                    price = score+F(loss, 48)*r-F(a, 48)+F(a-176, 48)*g
                elif j == 646:
                    price = score-F(91, 25)+F(3, 8)*g+F(31, 20)*r
                elif extended and j == 662:
                    price = 200*score-734+113*g+122*r
                elif steep and j == 734:
                    price = 200*score-(744*(1-g)+606*(g-r)+461*r)
                elif returns and j == 735:
                    price = 200*score-(720*(1-g)+645*(g-r)+533*r)
                elif burst and j == 736:
                    price = 200*score-742+230*r+1570*(g-r-triples)+40*triples
                elif routes and j >= 835:
                    if j in (835, 836):
                        intercept, slope0 = ((453770, 416600), (452918, 409000))[j-835]
                        price = score+F(3, 16)*r+(slope0*(g+r)-intercept)/100000
                    else:
                        strip = score-F(18, 5)+F(3, 8)*g
                        if j == 837:
                            price = strip+F(3, 2)*(r-(triples-quads))
                        else:
                            price = strip+3*r+F(11, 4)*(r+triples-g)
                elif shared and j >= 817:
                    y, f = z[20:22]
                    big = triples-quads
                    if j == 817:
                        price = y-f
                    elif j == 818:
                        price = r-y-f
                    elif j <= 820:
                        step, end, credit = (744, 606, 764) if j == 819 else (720, 645, 530)
                        old = step*(1-g)+end*g-(145 if j == 819 else 112)*r
                        price = score-(old+credit*(triples-36*big)/6)/200
                    elif j == 821:
                        twos = g-r-triples-big
                        price = score-F(423, 100)*(1-g)-F(3, 4)*(r+twos)-F(11, 4)*big
                    elif j < 829:
                        n, holes = 1-g+r, r+y
                        adj = (r+3*y-f)/2
                        base = (17*n-15*holes)/4+r+adj
                        if j < 825:
                            u = F(j-820, 32)
                            reward = 2*adj-holes+2*u*adj-u*u*(n+holes)/2
                        else:
                            u = F(j-822, 32)
                            reward = 4*u*holes-u*u*(n+holes)+free*(g-r-quads)
                        price = score-base-reward
                    else:
                        method, alternate = divmod(j-829, 2)
                        if not method:
                            factor = prob*min(F(1, 4), prob/2)
                            gain = (g-r+y)*factor+(y-floor_y)*(dmin+floor_y)*tangent
                        else:
                            singles = 2*f if method == 1 else g-r-triples-(y-f)
                            gain = prob*(singles+prob*(triples-7*big)/2)
                        if alternate:
                            price = score-(4576020*(1-g-r)+668734*gain)/10**6
                        else:
                            price = score-(4311750*(1-g-r)+64148*(720-75*g-112*r)/200+615110*gain)/10**6
                elif coupled and j >= 810:
                    price = score-(908536560-867161100*g-869534576*r)/200000000
                    if 811 <= j <= 814:
                        t0 = F(j-810, 200)
                        num = n0-12*R+10*t0
                        if t0 <= R < n0/2 and num > 0:
                            # First intersect the skew and matched lines in Y.
                            row = (4327*(1-g)+2638*r)/1024+free*(g-r-quads)
                            zig = (543*(1-g)+270*r)/128
                            ystar = (row-zig)*1024/1809
                            common = zig+F(15, 128)*ystar
                            decline = (563*F(13, 8)+20)/603
                            factor = F(61511, 25000)
                            derivative = factor*(n0*(num+10*t0)-20*t0*t0)/(n0-2*t0)**2
                            gap0 = price-factor*t0*num/(n0-2*t0)+t0*derivative
                            meet = (gap0+common-score)/(decline+derivative)
                            price = gap0-derivative*meet
                    elif j >= 815:
                        a0 = max(F(0), gap-9*(R-floor_y))/gap if 2*R < n0 else F(0)
                        gain = (g+floor_y-r)*a0*(min(F(1, 4), a0/2) if shared else min(F(2, 11), a0/3))
                        if j == 815:
                            price -= F(615110, 10**6)*gain
                        else:
                            price = score-F(228801, 50000)*(1-g-r)-F(334367, 500000)*gain
                elif paired and j >= 778:
                    third = F(228801, 50000)*(1-g-r)
                    if j < 780:
                        # At 778 evaluate at F = r, canceled by the six-layer term.
                        y = floor_y if j == 778 else r/2
                        chains = r if j == 778 else r/2
                        n, b = 1-g+r, r+y
                        adj = 2*y+(r-y-chains)/2
                        value2 = ((17*n-15*b)/4+r+3*adj-b+adj/4-(n+b)/128)
                        price = score-value2
                        if j == 778:
                            price = (8*bonus*price+13*(score-third-bonus*chains))/(8*bonus+13)
                    else:
                        index, method = divmod(j-780, 5)
                        num = (2, 4, 5, 6, 7, 8)[index]
                        u = F(num, 32)
                        d = F(7, 4)-4*u+u*u
                        y = r if method or num <= 6 else floor_y
                        n, b = 1-g+r, r+y
                        two = ((F(17, 4)-u*u)*n+r-(F(15, 4)-4*u+u*u)*b
                               +2*y+free*(g-r-quads))
                        if not method:
                            gain = (1+d)/2 if num <= 6 else (1+2*d)/3
                            price = score-two-gain*(y-mu+r+triples)
                        else:
                            a, b = ((4601636907, 5751791226),
                                    (4627152054, 6779734661))[(method-1)//2]
                            price = score-two
                            if method % 2:
                                # Set Y = r and F = 0 for cancellation.
                                price = (2*bonus*price+score-third)/(2*bonus+1)
                                d = (2*d+1)*bonus/(2*bonus+1)
                            weight = d*10**9/(b-a)
                            price = (price+weight*(score-F(a, 10**9)*(1-g-r)))/(1+weight)
                elif squeeze and j >= 761:
                    if j >= 776:
                        z0, method = j-769, 0
                    else:
                        t0, method = divmod(j-761, 3)
                        z0 = t0+2
                    u = F(z0, 32)
                    d = F(7, 4)-4*u+u*u
                    benefit = (1+d)/2 if z0 <= 6 else (1+2*d)/3
                    assert benefit == min((1+d)/2, (1+2*d)/3)
                    y = r if z0 <= 6 else 0
                    n, holes = 1-g+r, r+y
                    mass = 1-M+box[3][0]+box[2][0]
                    k = (mass-8*R)/mass if mass > 8*R else 0
                    val = ((17*n-15*holes)/4+r+2*y+4*u*holes-u*u*(n+holes)
                           +k*(g-r-quads)+benefit*(y+r+triples-mu))
                    price = score-val
                    if method:
                        a, b = ((4601636907, 5751791226),
                                (4627152054, 6779734661))[method-1]
                        weight = (d-benefit)*10**9/(b-a)
                        assert weight >= 0
                        price = (price+weight*(score-F(a, 10**9)*(1-g-r)))/(1+weight)
                elif returns and j >= 736+burst:
                    index, method = divmod(j-736-burst, 3)
                    u = F((2, 4, 6, 7, 8, 10, 12, 16)[index], 32)
                    length = 1-M+box[3][0]+box[2][0]
                    factor = (length-8*R)/length if length > 8*R else 0
                    loss = F(7, 4)-4*u+u**2
                    # Evaluate at Y = r. In a mixture the Y terms cancel.
                    val = ((4+F(1, 4)-u**2)*(1-g+r)+r
                           -(F(15, 4)-4*u+u**2)*2*r+2*r+factor*(g-r-quads))
                    price = score-val
                    if method:
                        a, b = ((4601636907, 5751791226),
                                (4627152054, 6779734661))[method-1]
                        d = F(b-a, 10**9)
                        price = (d*price+loss*(score-F(a, 10**9)*(1-g-r)))/(d+loss)
                elif broad and j == 662+extended:
                    price = 48*score-185+9*g+864*r
                elif odd and j == 693:
                    price = score-F(228801, 50000)*(1-g-r)
                elif slabs and j == limit-1:
                    price = score-F(4566214561, 10**9)*(1-g-r)
                elif slabs == 3 and j >= 663:
                    plan, index = divmod(j-663, 15)
                    rate, penalty = ((4601636907, 5751791226),
                                     (4627152054, 6779734661))[plan]
                    row = lower[index]
                    stats = (1, g, r, x, v, 2*p, delta, 2*lam, triples, quads)
                    y = -sum(c*u for c, u in zip(row[:10], stats, strict=True))*F(1, row[10])
                    price = score-(rate*(1-g-y)-penalty*(r-y))*F(1, 10**9)
                elif isolated:
                    a, b, c, d, f, i, k, l, m3, m4, coefficient = lower[j-647]
                    zmin = -(a+b*g+c*r+d*x+f*v+2*i*p+k*delta+2*l*lam
                             +m3*triples+m4*quads)*F(1, coefficient)
                    price = 200*score-(714-72*g-112*r+75*zmin+10*triples)
                elif j < 647+len(prices):
                    a, b, c = prices[j-647]
                    price = score+F(b, 200)*g+F(c, 200)*r-F(a, 200)
                else:
                    factors = constraints[j-647-len(prices)]
                    assert len(factors) in (4, 5)
                    data = (score, 1, mu-v, r, triples)
                    price = sum(a*z for a, z in zip(factors, data[:len(factors)], strict=True))
                rem -= F(coeff, 10**10)*price
            assert isinstance(rem, (int, F))
            return rem

        center = [(lo+hi)/2 for lo, hi in full]
        middle = value(center)
        least = middle
        for i, (_, hi) in enumerate(full):
            point = center.copy()
            point[i] = hi
            least -= abs(value(point)-middle)
        assert least > 0, (leaves, box, least)
        return least

    result = visit([(F(0), F(1))]*5)
    assert next(lines, None) is None
    print('Independent minima over', leaves, 'boxes', result, flush=True)
    return result
