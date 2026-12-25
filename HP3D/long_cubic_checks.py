"""Measure all 230 terms directly, including replacement factors on the physical sheet."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

import core_band
import long_cubic as alg
from merge_cubic_checks import extra
from reservation_bound_checks import combine
import shifted_bypass
from window_sheet import terms, score
from window_sheet_checks import samples

if not __debug__:
    raise RuntimeError('Enable assertions')

BAD = {'0': 5091, '2': 1357, '00012221': 444, '0002': 625}
EXAMPLES = [
    {'0': 7229662, '0022222': 195466, '0221': 162128, '022': 64595,
     '000022222': 39719, '0000222': 18860, '000022122': 5147, '02222': 4893,
     '002': 100, '1': 100},
    {'0': 5089942, '12': 713377, '000022222': 161196, '00022222': 104316, '022': 93639,
     '1222': 54039, '00022122': 24221, '00002': 19605, '002': 35217, '1': 74206,
     '0002': 19444, '11222': 23865, '2': 9872, '0001': 1255, '0010022122': 865,
     '01': 1305, '0001002': 604, '00101002': 121, '001010022122': 101, '001002': 70, '00101': 19},
    {'0': 4935956, '12': 832429, '00022222': 147463, '1': 149454, '022': 97382,
     '00002212201022222': 50402, '112': 76187, '01022122': 33166, '000022122': 25182,
     '01022222': 11750, '000022222': 6248, '11222': 6241, '2': 4420, '011022222': 1698,
     '002': 100}]


def counts(mix):
    z = combine(mix)
    for word, k in mix.items():
        if not word.count('0') or set(word) == {'0'}:
            continue
        text = word.replace('2', '1')
        j = text.index('1')
        runs = [len(s) for s in (text[j:]+text[:j]).split('1') if s]
        z[8] += k*sum(a == 1 and runs[i-1] > 1 for i, a in enumerate(runs))
    return z


def part():
    base = {24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 39, 40, 41, 42, 43, 51, 52,
            53, 54, 55, 60, 61}
    raw = {tuple(sorted(ids)): c for c, ids in terms()}
    assert len(raw) == 346
    def side(i):
        return i-286 if 310 <= i < 596 else i
    common = {k: v for k, v in raw.items() if all(side(i) in base for i in k)}
    assert len(common) == 92
    for i, j in ((0, 286), (286, 0)):
        def take(c, *ids):
            k = tuple(sorted(ids))
            assert k not in common and raw[k] == c
            common[k] = c
        # The 92 above already include the two 43,51,338 terms.
        assert common[tuple(sorted((43+i, 51+i, 52+j)))] == 2
        take(18, 26+i, 41+i, 64+j)
        take(8, 61+i, 66+j, 68+j)
        take(8, 41+i, 61+i, 67+j, 68+j)
        take(8, 51+i, 62+j)
        take(8, 41+i, 51+i, 63+j)
        take(2, 51+i, 56+i, 51+j)
        take(1, 51+i, 51+i, 57+j, 57+j)
        take(10, 34+i, 65+j)
        take(10, 25+i, 70+i, 75+j)
        take(10, 70+i, 86+i, 76+j)
        take(10, 72+i, 80+j)
    assert len(common) == 114
    selected = {k: v for k, v in raw.items() if {120, 121} & set(map(side, k))
                and not {29, 31, 170, 171} & set(map(side, k))}
    assert len(selected) == 116 and not set(selected) & set(common)
    assert all(v > 0 for k, v in raw.items() if k not in common)
    return common, selected


def windows():
    words = samples()
    ids = {w: k for k, w in enumerate({p[:-1] for p in words})}
    arcs = []
    for path, (flags, off) in words.items():
        gs = [1]*8+[c if c != 2 else 2+(11*i+off) % 41 for i, c in enumerate(flags)]+[1]*8
        r = int(path[2][0] == 0 and path[3][0] != 0)
        v = int(path[3][0] == 2 and path[3][1] != 0)
        g = int(path[3][0] != 0)
        x = int(path[3][0] == 2 and not path[3][1])
        row = []
        for bits, _ in shifted_bypass.masks(gs):
            def f(j):
                return bits[j-24][8+off+3]
            loss = r-f(25)+f(27)
            n, j, u, I = f(29), f(52), f(61), f(42)
            row.extend((f(120)-(1-g-2*r-v+loss), f(121)-(1-g-r-v+loss),
                        f(123)-(1-g-r), f(65)+r+2*n+f(31)-g, f(75)-n,
                        f(76)+loss+f(31)-n, f(86)-v-n, f(80)+f(31)+loss-r))
            expected = [f(70), f(72), f(34)+f(71), x-n-j, j, u+j-I, I-j,
                        I-u, n-I, I-j, u+j-I]
            for idx, a in zip((34, 71, 52, 124, 125, 126, 127, 128, 129, 178, 179), expected):
                row.extend((a-f(idx), f(idx)-a))
        arcs.append((ids[path[:-1]], ids[path[1:]], row))
    assert len(arcs) == 10267
    for k in range(60):
        p = [0]*len(ids)
        for _ in p:
            old = p.copy()
            for i, j, r in arcs:
                if p[i] > p[j]+r[k]:
                    p[i] = p[j]+r[k]
            if old == p:
                break
        assert all(p[i] <= p[j]+r[k] for i, j, r in arcs), k
    print(len(arcs)*60, 'physical window checks')


def check(z, cut, band, parts):
    h, x, g, r, v = z[:5]
    a = Q(375001, 100000)*h-Q(3, 8)*g-Q(9, 16)*(r+x+v)+Q(3, 23504)*(12*g+69*r-57*(x+v))
    rate = [Q(i, h) for i in z]
    def total(table, values):
        return sum(Q(c, 8)*prod(values[k] for k in ids) for ids, c in table.items())
    exact = Q(7, 2)+rate[2]-a/h+sum(total(table, rate) for table in parts)
    bound = alg.bound(z, cut, band)
    full = score(z)-a/h
    assert bound <= exact <= full
    low, high = band
    trial = rate.copy()
    trial[25] = trial[311] = low+cut
    trial[41] = trial[327] = Q(9, 10)-high
    grouped = 0
    for i, j in ((0, 286), (286, 0)):
        S = rate[3]-rate[2]-rate[4]+rate[i+27]
        for k, theta in ((0, Q(43, 100)), (1, Q(53, 100))):
            center = 1-rate[2]-(2-k)*rate[3]-(rate[4]-S)/2
            trial[i+120+k] = 2*center*theta-theta**2-Q(1, 40)*(rate[4]-S)
            trial[i+122+k] = 1
        data = (rate[j+29], rate[j+61], None, rate[j+52], rate[j+42])
        grouped += alg.slot(lambda idx: rate[i+idx], *rate[:4], rate[4], S, data,
                            low+cut, Q(9, 10)-high)
    assert grouped == total(parts[1], trial) <= total(parts[1], rate)
    assert min(alg.slacks(z)) >= 0
    assert alg.bound([7*c for c in z], cut, band) == bound
    return (max(core_band.affine(z))-a)/h, bound, exact, full


def trials():
    extra()
    parts = part()
    for mix, band in zip(EXAMPLES, alg.BANDS, strict=True):
        vals = check(counts(mix), Q(3, 40), band, parts)
        assert vals[0] < 0 and vals[1] > Q(17, 10000)
        print('Mixture', band, *(round(float(i), 8) for i in vals))
    z = counts(BAD)
    assert z[0] == 12500 and z[4]*20 == z[0]
    a, b, c, d = check(z, Q(1, 20), alg.BANDS[1], parts)
    assert a < -Q(5, 1000000) and c < -Q(11, 1000000) and d > Q(278, 10000)
    bonus = Q(10*(z[73]*z[369]+z[83]*z[359]), 8*z[0]**2)
    assert bonus > Q(135, 10000)
    print('Obstruction', a, b, c, d, 'two terms', bonus)
    rng = Random(302)
    examples = [{''.join(s)+'1': 1, '0': 9, '1': 3} for s in product('012', repeat=5)]
    examples += [{''.join(rng.choices('012', k=20))+'1': rng.randrange(1, 10),
                  '0': 350, '1': rng.randrange(100, 280), '2': 75} for _ in range(100)]
    for mix in examples:
        z = counts(mix)
        h, x, g, r, v = z[:5]
        if 10*v > h or 1000*(v+x) > 271*h:
            continue
        check(z, Q(v, 2*h), (Q(0), Q(9, 10)), parts)
    print('Adversarial cases and scale checks passed')


if __name__ == '__main__':
    trials()
    windows()
