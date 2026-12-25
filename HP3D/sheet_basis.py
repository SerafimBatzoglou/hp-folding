"""Exact linear compression of the window scores. See SHEET_BASIS.md."""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod
from pathlib import Path

import fourth_run_profile
import window_sheet
from availability_gain import LINES as AVAILABLE
from fourth_run import LINES as RUNS

if not __debug__:
    raise RuntimeError("Enable assertions")


@cache
def coordinates():
    lines = Path(__file__).with_name('sheet_basis.txt').read_text().splitlines()
    basis = tuple(map(int, lines[0].split()))
    rows = {}
    for line in lines[1:]:
        name, *terms = line.split()
        assert int(name) not in rows
        a = tuple(tuple(map(int, x.split(':'))) for x in terms)
        assert all(0 <= i < len(basis) and 1 <= abs(v) <= 2 for i, v in a)
        assert len(set(i for i, _ in a)) == len(a)
        rows[int(name)] = a
    assert len(basis) == 130 and basis[:26] == (*range(24), 300, 301)
    assert all(rows[j] == ((i, 1),) for i, j in enumerate(basis))
    assert set(rows) == set(basis[:26]) | {i for _, js in window_sheet.terms() for i in js}
    return basis, rows


# Each suppressed coordinate j contributes with the indicated multipliers
# to the retained coordinates. Mirror pairs keep the same signs.
MOVES = {
    33: {32: 1}, 35: {34: 1},
    106: {80: 1, 104: -1}, 107: {93: 1, 105: -1},
    112: {77: -1, 80: 1, 104: -1}, 113: {78: -1, 93: 1, 105: -1},
    118: {77: -1, 80: 1, 104: -1}, 119: {78: -1, 93: 1, 105: -1},
    120: {77: 1, 80: -2, 83: 1, 104: 2}, 121: {78: 1, 93: -2, 95: 1, 105: 2},
    124: {77: -1, 80: 1, 104: -1, 122: -1},
    125: {78: -1, 93: 1, 105: -1, 123: -1},
}
KEPT = tuple(i for i in range(130) if i not in MOVES)


def reduce_vector(x):
    """Apply the 118-by-130 map to an ordinary vector of basis coordinates."""
    z = list(x)
    for j, mapping in MOVES.items():
        for i, c in mapping.items():
            assert i in KEPT and i >= 26
            z[i] += c*x[j]
    return tuple(z[i] for i in KEPT)


def compress(row):
    """This also works on individual arc labels, before averaging."""
    basis, _ = coordinates()
    return reduce_vector([row[i] for i in basis])


def graph():
    return [(a, b, compress(w)) for a, b, w in fourth_run_profile.graph()]


@cache
def factors():
    """Terms in eighths evaluated on the compressed coordinates."""
    _, rows = coordinates()
    place = {i: k for k, i in enumerate(KEPT)}
    d = {j: tuple((place[i], c) for i, c in r if i in place) for j, r in rows.items()}
    return tuple((c, tuple(d[i] for i in js)) for c, js in window_sheet.terms()
                 if all(d[i] for i in js))


def score(z):
    """Contacts per H, given totals of the compressed arc labels."""
    h = z[0]
    value = (28*h+8*z[2])*h**4
    for c, term in factors():
        value += c*prod(sum(w*z[i] for i, w in row) for row in term)*h**(5-len(term))
    return Fraction(value, 8*h**5)


def upper(z):
    """Signed k=11 HALO price on a vector of totals, before normalization."""
    h, x, g, r, v = z[:5]
    ell = x+v
    return 5*h-Fraction(g, 2)-Fraction(3*(r+ell), 4)-Fraction(57*ell-69*r-12*g, 5876)


def offers(z):
    """Linear lower prices before normalization. See SHEET_BASIS Section 3."""
    h, _, g, r, _, t, w, y, f = z[:9]
    isolated, k, d = z[23:26]
    a, b, c = 2*r+t-g, g-r-2*t+w, t-w
    yield Fraction(744*h-138*g-145*r, 200)
    yield Fraction(720*h-75*g-112*r, 200)
    yield Fraction(742*h-1570*g+1340*r+1530*t, 200)
    yield Fraction(543*(h-g-r)+828*r-15*(r-y)-208*f, 128)
    yield Fraction(720*h-75*g-300*(r-c), 200)
    yield Fraction(714*h-72*g-112*r+10*t+75*isolated, 200)
    yield Fraction(720*h-45*g-280*a-320*b-405*c, 200)
    for p, alpha, rho, mu, beta in AVAILABLE:
        yield Fraction(p*h-alpha*(g+r)+rho*r-mu*(r-y)+beta*f, 100000)
    yield Fraction(720*h-45*g-238*r-167*k, 200)
    yield Fraction(720*h-75*g-515*a-72*b-16*c, 200)
    for p, alpha, rho, mu, beta, eta in RUNS:
        yield Fraction(p*h-alpha*(g+r)+rho*r-mu*(r-y)+beta*f-eta*d, 100000)


def margin(z):
    """Exact normalized comparison at this profile. Not a global bound."""
    return (max(z[0]*score(z), *offers(z))-3*upper(z)/4)/z[0]


def rank(rows, prime=1009):
    """Modular echelon lower bound. No zero test over Q relies on this."""
    pivots = {}
    for r in rows:
        v = {i: x % prime for i, x in r.items() if x % prime}
        while v:
            p = min(v)
            if p not in pivots:
                a = pow(v[p], -1, prime)
                pivots[p] = {i: a*x % prime for i, x in v.items()}
                break
            t = v[p]
            for i, x in pivots[p].items():
                b = (v.get(i, 0)-t*x) % prime
                if b:
                    v[i] = b
                else:
                    v.pop(i, None)
    return len(pivots)


def check_graph():
    basis, rows = coordinates()
    edges = fourth_run_profile.graph()
    out, back = defaultdict(list), defaultdict(list)
    for i, j, w in edges:
        out[i].append((j, w))
        back[j].append(i)
    seen, queue = {0}, deque([0])
    while queue:
        for i in back[queue.popleft()]:
            if i not in seen:
                seen.add(i)
                queue.append(i)
    assert len(seen) == 784
    # All arc differences between the full and reconstructed columns
    # must telescope. Construct potentials using one path from the root.
    path = {0: [0]*window_sheet.SIZE}
    queue = deque([0])
    cycles = []
    while queue:
        a = queue.popleft()
        for b, w in out[a]:
            cost = [x+y for x, y in zip(path[a], w, strict=True)]
            if b not in path:
                path[b] = cost
                queue.append(b)
                continue
            d = [cost[i]-path[b][i] for i in basis]
            for j, form in rows.items():
                assert cost[j]-path[b][j] == sum(c*d[i] for i, c in form)
            cycles.append({i: v for i, v in enumerate(d) if v})
    assert len(path) == len(seen) and len(cycles) == len(edges)-783
    assert rank(cycles) == 130
    print('Cycles', len(cycles), 'rank 130, columns', len(rows), 'zero',
          sum(not x for x in rows.values()), 'entries', sum(map(len, rows.values())))


def polynomial():
    """Expand the original price on the 130 independent means, setting h=1."""
    _, rows = coordinates()
    d = Counter({(): 28, (2,): 8})
    for c, js in window_sheet.terms():
        for choices in product(*(rows[j] for j in js)):
            d[tuple(sorted(i for i, _ in choices if i))] += c*prod(v for _, v in choices)
    return {k: v for k, v in d.items() if v}


def check_polynomial():
    terms = polynomial()
    rows = defaultdict(Counter)
    for m, c in terms.items():
        for k, i in enumerate(m):
            rows[m[:k]+m[k+1:]][i] += c
    for r in rows.values():
        for j, form in MOVES.items():
            assert r[j] == sum(c*r[i] for i, c in form.items())
    # Gradients of G, R, T, W, Y, F, Z, K, d, L.
    extra = [{i: 1} for i in (2, 3, 5, 6, 7, 8, 23, 24, 25)]+[{1: 1, 4: 1}]
    a, b = rank(rows.values()), rank([*rows.values(), *extra])
    assert (a, b) == (109, 117)
    reduced = {m: v for m, v in terms.items() if set(m).isdisjoint(MOVES)}
    print('Monomials', len(terms), 'reduced', len(reduced), 'products', len(factors()))
    print('Gradient ranks', a, b)


if __name__ == '__main__':
    check_graph()
    check_polynomial()
