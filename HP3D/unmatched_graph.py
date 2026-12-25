"""No adjacent 02 or 20. Linearized sheet on the graph of UNMATCHED_GRAPH."""
from collections import Counter, defaultdict
from functools import cache
from itertools import product

import clean_cone_proof as cone
import single_groups_proof as prior
import single_long_proof
from window_sheet import terms, SIZE

if not __debug__:
    raise RuntimeError("Enable assertions")

ALLOWED = frozenset(s for s in map(''.join, product('012', repeat=3))
                    if '02' not in s and '20' not in s)
LENGTHS = (1, 1, 2, 2, 3, 4, 5, 6, 7, 1)
ADDED = (740, 741)
CLEAR = {122, 408, 123, 409, 609, 701, 603, 695}
LOWER = CLEAR | {601, 693}
SPLIT = {420: 1, 134: 1, 423: 26, 137: 26}


def subtract(a, b):
    return tuple(x-y for x, y in zip(a, b, strict=True))


def rates(z):
    """Unscaled intensities, with total mass given by dotting with LENGTHS."""
    q = list(prior.coefficients(z)[:10])
    q[2] = z[3]
    return tuple(q)


def project(z):
    a = prior.project(z)
    h, x = z[:2]
    b = x-z[26]
    a[123] = a[409] = a[609] = a[701] = h-x-3*b+z[30]
    a[603] = a[695] = h-x-2*b
    return tuple(a)


def extras():
    for changes in ({7: -1, 89: -1, 375: -1, 600: 1, 692: 1, 601: 1, 693: 1},
                    {8: 1}, {301: 1, 606: 1, 698: 1, 89: -1, 375: -1}):
        yield tuple(changes.get(i, 0) for i in range(SIZE))


def residual(z, M):
    q = rates(z)
    return tuple(v-sum(c*x for c, x in zip(col, q) if c)
                 for v, col in zip(project(z), zip(*M), strict=True))


def features(graph):
    basis = []
    for i, s in enumerate(prior.PERIODS):
        z = cone.sums(graph[(s*7)[j:j+7]] for j in range(len(s)))
        a = project(z)
        basis.append(subtract(a, basis[2]) if 3 <= i <= 8 else a)
    assert all(row[0] == n for row, n in zip(basis, LENGTHS, strict=True))
    return basis


def potentials(graph, values):
    """Certify nonnegative sums for all directed cycles, column by column."""
    states = sorted({e[:6] for e in graph})
    ids = {s: i for i, s in enumerate(states)}
    endpoints = [(ids[e[:6]], ids[e[1:]]) for e in graph]
    for col in zip(*values, strict=True):
        d = [0]*len(ids)
        for _ in range(len(ids)):
            stable = True
            for (i, j), c in zip(endpoints, col):
                if d[i]+c < d[j]:
                    d[j] = d[i]+c
                    stable = False
            if stable:
                break
        assert all(d[i]+c >= d[j] for (i, j), c in zip(endpoints, col))


def reduced_terms(graph, M):
    assert not any(set(js).intersection(ADDED) for _, js in terms())
    tests = []
    for word, z in graph.items():
        a = project(z)
        b = residual(z, M)
        c, d = (int(word.endswith(p)) for p in ('212', '2112'))
        assert sum(x*y for x, y in zip(rates(z), LENGTHS)) == z[0]
        tests.append((*rates(z), *(z[i]-a[i] for i in LOWER),
                      z[122]-a[122]-2*c-d, z[408]-a[408]-2*c-d,
                      z[123]-a[123]-c, z[409]-a[409]-c,
                      *(-b[i] for i in (88, 89, 374, 375)),
                      *(z[i]-z[j] for i, j in SPLIT.items())))
    potentials(graph, tests)
    differences = list(cone.differences(graph))
    before = [prior.project(v) for v in differences]
    after = [project(v) for v in differences]
    res = [residual(v, M) for v in differences]
    moving = {j for j in range(SIZE) if any(v[j] for v in res)}
    fixed = {i for i in range(SIZE) if i not in moving}
    keep = {0, 1, 2, 3, 5, 6, 7, 8, 23, 300, 301}
    tab = []
    bonus = []
    for c, js in terms():
        changed = [i for i in js if i in LOWER]
        if single_long_proof.OMIT.intersection(js):
            assert c > 0
        if changed:
            assert c > 0
            if len(changed) > 1:
                assert sorted(changed) in ([601, 603], [693, 695])
        if not all(any(z[j] for z in before) for j in js):
            assert any(all(v[j] == 0 for v in after+M) for j in js)
            continue
        tab.append((c, js))
        keep.update(js)
        other = [i for i in js if i in moving]
        if len(other) > 1:
            assert c > 0
            if len(set(other)) == 1:
                assert sorted(Counter(js).values()) == [2, 2]
            else:
                assert sorted(other) in ([89, 374], [88, 375]) and len(js) == 3
        if not changed or changed[0] not in (122, 123, 408, 409):
            continue
        i = changed[0]
        if all(j in fixed or j in SPLIT for j in js if j != i):
            factors = tuple(SPLIT.get(j, j) for j in js if j != i)
            assert not set(factors).intersection(LOWER) and set(factors) <= fixed
            keep.update(factors)
            if i in (122, 408):
                bonus.extend(((2*c, factors+(740,)), (c, factors+(741,))))
            else:
                bonus.append((c, factors+(740,)))
    assert all(j in fixed for j in (123, 409, 603, 695, 609, 701))
    assert len(keep) == 223 and len(tab) == 190 and len(bonus) == 44
    return sorted(keep), tuple(tab+bonus)


def minimize(graph, M, keep):
    """Move the common continuation 111111 into state potentials, then quotient."""
    t, _, d = extras()
    labels = {}
    for s, z in graph.items():
        w = residual(z, M)
        charges = tuple(w[i]-(z[3]-z[7])*t[i]-z[301]*d[i] for i in keep)
        labels[s] = rates(z)+charges+(int(s.endswith('212')), int(s.endswith('2112')))
    states = sorted({a[:6] for a in graph})
    p = {s: cone.sums(labels[(s+'111111')[j:j+7]] for j in range(6)) for s in states}
    codes, out, edges = {}, defaultdict(list), {}
    for s, raw in labels.items():
        v = cone.sums((raw, subtract(p[s[1:]], p[s[:6]])))
        a = codes.setdefault(v, len(codes))
        out[s[:6]].append((a, s[1:]))
        edges[s] = a, v
    colors = dict.fromkeys(states, 0)
    while True:
        parts = {}
        new = {s: parts.setdefault(tuple(sorted((a, colors[b]) for a, b in out[s])), len(parts))
               for s in states}
        if new == colors:
            break
        colors = new
    result = {(colors[s[:6]], colors[s[1:]], i): row for s, (i, row) in edges.items()}
    assert len(set(colors.values())) == 73 and len(result) == 186
    arcs = []
    for (i, j, _), row in sorted(result.items()):
        q = tuple(m*a for m, a in zip(LENGTHS, row[:10]))
        assert sum(q) == 1
        r = [0]*SIZE
        for col, x in zip(keep+list(ADDED), row[10:], strict=True):
            r[col] = x
        z = tuple(v+sum(c*x for c, x in zip(col, row[:10]) if c)
                  for v, col in zip(r, zip(*M), strict=True))
        arcs.append((i, j, q, tuple(r), z))
    for r in extras():
        arcs.append((72, 72, (0,)*10, r, r))
    return arcs


@cache
def model():
    graph = cone.gap_graph(ALLOWED)
    assert len(graph) == 577
    M = features(graph)
    keep, tab = reduced_terms(graph, M)
    return M, tab, minimize(graph, M, keep)


if __name__ == '__main__':
    m, terms0, arcs = model()
    print(len(terms0), 'terms', len(arcs)-3, 'arcs plus three auxiliary rates')
