"""Remove isolated matched longs and charge them as copies of 00002."""
from functools import cache

import clean_cone_proof as cone
import fourth_run_profile
import unmatched_graph as old
from window_sheet import terms, SIZE

if not __debug__:
    raise RuntimeError("Enable assertions")

ALPHABET = dict(zip('012lmr', [(0, 0, 0), (1, 0, 0), (2, 0, 0),
                              (0, 1, 0), (2, -1, 1), (0, 0, -1)]))
NEXT = {'0': '01l', '1': '012', '2': '12', 'l': 'm', 'm': 'r', 'r': '0l'}
LOWER = old.LOWER | {23, 89, 375, 120, 406, 606, 698}
COMMON = {0, 1, 2, 3, 4, 5, 6, 7, 8, 23, 300, 301}
LENGTHS = (*old.LENGTHS, 5)
LINKED_NEXT = {**NEXT, 'm': 'rb', 'b': 'm'}
LINKED_LOWER = LOWER | {i+p for i in (56, 57, 121, 134, 137, 208, 600)
                       for p in ((0, 92) if i == 600 else (0, 286))}


@cache
def charges(linked=False):
    names = {v: c for c, v in ALPHABET.items()}
    follow = LINKED_NEXT if linked else NEXT
    if linked:
        names[0, 1, -1] = 'b'
    raw = {}
    for a, b, row in fourth_run_profile.graph(True)[0]:
        if any(x not in names for x in a+(b[-1],)):
            continue
        word = ''.join(names[x] for x in a+(b[-1],))
        if all(y in follow[x] for x, y in zip(word, word[1:])):
            raw[word] = row
    strings = list(follow)
    for _ in range(6):
        strings = [s+x for s in strings for x in follow[s[-1]]]
    assert len(raw) == (957 if linked else 873) and set(raw) == set(strings)
    return raw


def graph(linked=False):
    follow = LINKED_NEXT if linked else NEXT
    root = '111111', '111111'
    seen = {root: 0}
    states = [root]
    edges = []
    for a, b in states:
        for c in follow[a[-1]]:
            u = a+c
            s = c if c in '12' else '0' if a[-1] == '1' else ''
            v = b+s
            dst = u[1:], v[-6:]
            if dst not in seen:
                seen[dst] = len(states)
                states.append(dst)
            edges.append((seen[a, b], seen[dst], u, v if s else ''))
    assert (len(states), len(edges)) == ((2902, 5905) if linked else (1926, 3932))
    return states, edges


def period():
    # Two ordinary zeros, assigned zero, long, assigned zero.
    s = '00lmr'*3
    return cone.sums(charges()[s[i:i+7]] for i in range(5))


def extended_table(M, E):
    marker = period()
    assert min(marker) >= 0 and marker[:5] == (5, 0, 1, 1, 1)
    A = old.model()[1]
    active = set(j for _, js in A for j in js)
    columns = COMMON | active
    live = {j for j in range(SIZE) if marker[j] or any(v[j] for v in M)
            or any(r[j] for _, _, _, r, _ in E)}
    extra = [(c, js) for c, js in terms() if (c, js) not in A and set(js) <= live]
    assert len(extra) == 22
    new = {j for _, js in extra for j in js}-columns
    # Old residuals store only the originally required columns.
    # Check new factors and the inactive factors in negative products separately.
    negative = {j for c, js in terms() if c < 0 for j in js}
    lost = negative-live
    assert lost == {39, 325}
    check = new | lost | {4}
    assert len(new) == 10 and not new.intersection(old.LOWER)
    assert all(not any(v[i] for i in check) for v in list(M)+list(old.extras()))
    clean = {w: z for w, z in charges().items() if set(w) <= set('012')}
    assert len(clean) == 577
    for z in cone.differences(clean):
        assert not any(z[i] for i in check)
    moving = {j for j in live if any(r[j] for _, _, _, r, _ in E)}
    for c, js in extra:
        assert not any(i in moving for i in js)
    for c, js in terms():
        if c < 0:
            assert not LOWER.intersection(js)
        if set(js)-live:
            assert c > 0 or lost.intersection(js)
    return A+tuple(extra), sorted(columns | new | lost)


def paths(V, columns, linked=False):
    raw = charges(linked)
    t, _, d = old.extras()
    ordinary, marker = V[0], V[-1]

    @cache
    def projected(s):
        if not s:
            return (0,)*SIZE
        z = list(old.project(raw[s]))
        z[740], z[741] = int(s.endswith('212')), int(s.endswith('2112'))
        return z

    @cache
    def debit(u):
        z = raw[u]
        g, r, v, y = z[2], z[3], z[4], z[7]
        return tuple(z[i]-(1-g-r-3*v)*ordinary[i]-v*marker[i]
                     -(r-y-v)*t[i]-(z[301]-v)*d[i] for i in columns)

    states, edges = graph(linked)
    ids = [columns.index(j) for j in (122, 408, 123, 409)]
    for j, k, u, s in edges:
        p = projected(s)
        diff = [x-p[i] for x, i in zip(debit(u), columns, strict=True)]
        for i in ids[:2]:
            diff[i] -= 2*p[740]+p[741]
        for i in ids[2:]:
            diff[i] -= p[740]
        if linked:
            for shift in (0, 286):
                if u.endswith('b'):
                    for i in (27, 33, 134, 137):
                        diff[columns.index(i+shift)] -= 1
                    for i in (80, 83, 131, 136, 157, 174, 175, 176, 177):
                        diff[columns.index(i+shift)] += 1
                if u.endswith('lmb'):
                    diff[columns.index(83+shift)] += 1
        yield j, k, diff


def compare(V, columns, linked=False):
    # F is counted externally. The two separator counts are computed
    # on the output, so there is no need to compare them on the input.
    columns = sorted(set(columns)-{8, 740, 741})
    rows = list(paths(V, columns, linked))
    lower = LINKED_LOWER if linked else LOWER
    potentials = {0: (0,)*len(columns)}
    for i, j, v in rows:
        if j not in potentials:
            potentials[j] = tuple(a+b for a, b in zip(potentials[i], v))
    assert len(potentials) == (2902 if linked else 1926)
    exact = [k for k, v in enumerate(columns) if v not in lower]
    for i, j, row in rows:
        assert all(potentials[i][k]+row[k] == potentials[j][k] for k in exact)
    for col in lower:
        k = columns.index(col)
        p = [0]*len(potentials)
        for _ in range(len(p)):
            stable = True
            for i, j, data in rows:
                if p[i]+data[k] < p[j]:
                    p[j] = p[i]+data[k]
                    stable = False
            if stable:
                break
        assert all(p[i]+v[k] >= p[j] for i, j, v in rows)
    return len(exact), len(lower)


@cache
def model():
    M, _, E = old.model()
    table, columns = extended_table(M, E)
    V = [*M, period()]
    counts = compare(V, columns)
    out = [(a, b, (*q, 0), r, z) for a, b, q, r, z in E]
    # For integer reconstruction the last row carries five units of mass.
    out.append((72, 72, (0,)*10+(5,), (0,)*SIZE, V[-1]))
    print(len(table), 'products,', *counts, 'equalities and inequalities')
    return V, table, out


if __name__ == '__main__':
    model()
