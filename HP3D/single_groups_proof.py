"""Path potentials and quartic multipliers for SINGLE_GROUPS."""
from fractions import Fraction as Q
from pathlib import Path

import clean_cone_proof as cone
import single_groups
import single_long_proof as previous

H = cone.H
PERIODS = previous.PERIODS+('1',)
CERT = Path(__file__).with_name('single_groups_weights.txt')


def expanded():
    for word, z in cone.gap_graph(single_groups.ALLOWED).items():
        flags = [word.endswith('0'+'1'*k+'0') for k in range(2, 6)]
        flags.append(word == '0111111')
        yield word, (*z, *flags)


def project(z):
    h, x, g, r, _, triples, _, y = z[:8]
    a = cone.projected(z[:780])
    a[92] = a[378] = 0
    a[122] = a[408] = h-4*(x-z[26])-x+z[30]
    a[601] = a[693] = r-y-(g-r-triples)
    return a


def coefficients(z):
    h, x, g, r, _, _, _, y, f = z[:9]
    b = x-z[26]
    exact = z[30], z[34], z[36], z[44], z[202]
    q = b-sum(exact)
    free = x-6*q-sum(i*v for i, v in enumerate(exact, 1))
    return (h-g-r, free, r-b, *exact, q, g-x-r-b, r-y, f, z[301], *z[780:])


def differences(graph):
    # With five additional counters each history path needs five more slots.
    tree = {'000000': (0,)*785}
    queue = list(tree)
    for a in queue:
        for c in '012':
            if a+c not in graph:
                continue
            b = a[1:]+c
            z = cone.sums((tree[a], graph[a+c]))
            if b not in tree:
                tree[b] = z
                queue.append(b)
            else:
                yield tuple(i-j for i, j in zip(z, tree[b], strict=True))
    assert set(tree) == {s[:-1] for s in graph} == {s[1:] for s in graph}


def extra(i):
    # Columns for the two single-group constraints and the RELEASE offer.
    a = int(i >= 13)-Q(int(i == 2), 2)
    b = max(0, i-12)-int(i == 9)
    w = PERIODS[i] if i < 10 else ''
    h = int(bool(w))
    x = Q(w.count('2'), len(w) or 1)
    r = Q((w*2).count('01')-(w.count('01')), len(w) or 1)
    g = h-Q(w.count('0'), len(w) or 1)
    c = (Q(3, 4*5876)*(57*x-69*r-12*g)+Q(14, 5)*(Q(51, 1000)*h-x)-cone.EPS*h)
    return a, b, c


def basis():
    graph = dict(expanded())
    diff = list(differences(graph))
    for i in range(18):
        cone.nonnegative(graph, lambda z: coefficients(z)[i])
    for j in cone.LOWER:
        cone.nonnegative(graph, lambda z: z[j]-project(z)[j])
    for f in (lambda z: z[7], lambda z: z[3]-z[7]-z[301],
              lambda z: z[0]-z[2]-2*z[3]+z[7]-z[301],
              lambda z: coefficients(z)[2]-sum(z[780:]),
              lambda z: coefficients(z)[9]-sum(i*v for i, v in enumerate(z[780:], 1))):
        cone.nonnegative(graph, f)

    def period(s):
        return cone.sums(graph[(s*7)[j:j+7]] for j in range(len(s)))
    rows = []
    for i, s in enumerate(PERIODS):
        z = period(s)
        assert coefficients(z) == tuple(int(i == j) for j in range(18))
        rows.append([x*(H//len(s)) for x in project(z)])
    for changes in ({7: -1, 89: -1, 375: -1, 600: 1, 692: 1, 601: 1, 693: 1},
                    {8: 1}, {301: 1, 606: 1, 698: 1, 89: -1, 375: -1}):
        rows.append([H*changes.get(i, 0) for i in range(780)])
    for k in range(2, 7):
        a = project(period('0'+'1'*k))
        rows.append([H*v-2*rows[2][i]-(k-1)*rows[9][i] for i, v in enumerate(a)])

    columns = set(range(9)) | {23, 300, 301}
    change = [project(z) for z in diff]
    for c, js in cone.sheet.terms():
        if previous.OMIT.intersection(js):
            assert c > 0 and any(all(z[j] == 0 for z in change) for j in js)
        elif cone.LOWER.intersection(js):
            assert c > 0 and sum(i in cone.LOWER for i in js) == 1
        if all(any(z[j] for z in change) for j in js):
            columns.update(js)
        else:
            assert any(all(v[j] == 0 for v in rows) for j in js)
    for w, v in zip(diff, change, strict=True):
        q = coefficients(w)
        lengths = tuple(map(len, PERIODS))+(1,)*8
        masses = tuple(x*y for x, y in zip(lengths, q, strict=True))
        assert sum(masses[:10]) == w[0]
        for j in columns:
            assert H*v[j] == sum(row[j]*a for row, a in zip(rows, masses, strict=True)), j
    print(len(graph), 'arcs', len(diff), 'differences', len(columns), 'columns')
    return rows


def check():
    cone.verify(basis(), CERT, 7722, aux=8, extra=extra)


if __name__ == '__main__':
    check()
