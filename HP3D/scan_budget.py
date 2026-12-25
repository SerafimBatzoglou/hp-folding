"""Shared allowances for the first variation of the six-payment estimate."""
from fractions import Fraction as F
from itertools import combinations_with_replacement as powers
from math import lcm
from pathlib import Path

from paired_cubic import Form, COMMON, conditions
from scan_ratio_checks import mul
import sparse_perturbation as alg
import zero_match as zm

if not __debug__:
    raise RuntimeError('Enable assertions')

FILE = Path(__file__).with_name('scan_budget_weights.txt')
PRICES = FILE.with_name('scan_budget_prices.txt')
ETA = F(1, 7500)
SLOPE = 14
A = tuple(F(i, 10**6) for i in (189, 2914, 1096, 1110, 671, 1037))
K = tuple(F(i, 100) for i in (41, 220, 90, 90, 152, 400))
W = tuple(F(i, 100) for i in (92, 270, 280, 280, 260, 210))


def read():
    data = {}
    for line in PRICES.read_text().splitlines():
        head, *entries = line.split()
        if head == '@':
            a, b = map(F, entries)
            assert (a, b) not in data
            data[a, b] = rows = []
        else:
            terms = tuple((int(k), F(int(w), 10**10))
                          for k, w in zip(entries[::2], entries[1::2], strict=True))
            assert all(0 <= k < 41 and w > 0 for k, w in terms)
            rows.append((F(int(head), 10**10), terms))
    assert tuple(data) == zm.BANDS and all(len(y) == 210 for y in data.values())
    return data


def joint_bound(L):
    v, s, t, u, w, b, d, a, c = L[:9]
    return (v+min(0, s)+min(0, t)+min(0, a, u+min(0, b))+min(0, c, w+min(0, d))
            +min(0, *L[9:15])+min(0, *L[15:21]))


def local(delta):
    v, S, T, u, w, b, d, a, c = delta[:9]
    yield from (S, v-S, T, v-T, b, u-b, a, v-a-u, d, w-d, c, v-c-w)
    for mask in range(1, 64):
        val = sum(delta[9+i] for i in range(6) if (mask >> i) & 1)
        yield v-val
        yield v+val


def deviations():
    # Only the last fifteen entries, which do not depend on the band.
    z = [Form({k: 1}) for k in range(780)]
    def one(i):
        n, u, j, I, d, S = zm.base.observed(z, i)
        return S, u, I-j, z[3]-S-z[i+31]
    return (z[4], *(u for pair in zip(one(0), one(286)) for u in pair),
            *(z[k]-z[k+286] for k in (29, 52, 71, 187, 199, 203)))


def estimates(index, band, table, prices, delta):
    pure, aux = alg.expansion(band, table)
    minimum = min(pure.get(k, 0)*F(1, mul(k)) for k in powers(range(10), 3))
    assert minimum >= A[index]
    linear = {key: Form() for key in zm.PAIRS}
    streams = [[Form() for _ in delta] for _ in range(10)]
    twice = [0]*10
    triple = 0
    high = Form()
    for (i, j, k), w in pure.items():
        assert i <= j <= k < 25
        if k < 10:
            continue
        if j < 10:
            linear[i, j] += w*delta[k-10]
        else:
            cost = abs(w) if k >= 19 else max(0, -w)
            if i < 10:
                twice[i] += cost
            else:
                triple += cost
    for (i, j, k), w in aux.items():
        assert i <= j < 25 <= k < 805
        if j < 10:
            continue
        if i < 10:
            streams[i][j-10][k-25] = w
        else:
            cost = abs(w) if j >= 19 else max(0, -w)
            high[k-25] = high.get(k-25, 0)+cost
    yield Form({0: 140-max(twice)-triple/20})-high
    for (i, j), old in zip(zm.PAIRS, zm.costs(band, table[0]), strict=True):
        penalty = K[index]+int(index == i == j == 0)
        yield Form(old)+linear[i, j]+(1+int(i != j))*penalty*delta[0]
    raw = [conditions([int(i == j) for j in range(780)], band, 0, F(1, 20)) for i in COMMON]
    E = [Form(zip(COMMON, vals)) for vals in zip(*raw, strict=True)]
    lower = []
    for i, group in enumerate(streams):
        entries = prices[i*21:i*21+21]
        for d, (a, terms) in zip(group+[-1*w for w in group[9:]], entries, strict=True):
            yield d-Form({0: a})+sum((w*E[k] for k, w in terms), Form())
        lower.append(joint_bound([a for a, _ in entries]))
    assert min(lower) >= -W[index], (band, min(lower), float(min(lower)))
    linear_loss = K[index]+W[index]+(1-band[0]/band[1])**2*int(index == 0)
    gap = A[index]-ETA*(linear_loss+140*ETA)
    assert gap > 0 and linear_loss+140*(ETA+F(1, 20)) <= SLOPE
    print(band, len(pure)+len(aux), 'minimum', float(minimum), 'flow', float(min(lower)),
          'guaranteed excess', gap, flush=True)


def verify():
    graph = zm.base.fourth_run_profile.graph()
    delta = deviations()
    def check(row):
        den = lcm(*(w.denominator for w in row.values()))
        terms = [(i, int(w*den)) for i, w in row.items() if w]
        assert zm.potentials([(a, b, sum(w*z[i] for i, w in terms)) for a, b, z in graph])
    for row in local(delta):
        check(row)
    prices = read()
    count = 138
    for index, (band, table) in enumerate(zm.read(FILE).items()):
        for k, row in enumerate(estimates(index, band, table, prices[band], delta)):
            check(row)
            count += 1
        assert k == 265
    print(count, 'inequalities on', len(graph), 'arcs,', count*len(graph), 'tests')


if __name__ == '__main__':
    verify()
