"""Independent path enumeration, rectangular sheet pricing and quotient audit."""
from collections import Counter, defaultdict
from itertools import product
from random import Random

import shifted_bypass as original
import slide
import window_sheet as graph

if not __debug__:
    raise RuntimeError("Enable assertions")


def column(p, j):
    return 24+286*p+j if j < 286 else 310+92*p+j


def charges():
    # Rebuild the cost in a physical rectangle large enough for all
    # events at full depth. Each column has two rows per scan.
    w = 64
    anchors = {(slide.row(y, z), slide.index(y, z, 31, w))
               for y in range(2) for z in (4, 5)}
    table = Counter()
    for loss, factors in original.terms(w, 2, 10):
        row, _, station = factors[0]
        if (row, station) not in anchors:
            continue
        assert len({i for i, _, _ in factors}) == len(factors)
        monomial = tuple(sorted(column(i//2 % 2, k) for i, k, _ in factors))
        if any(72 <= j < 84 or 190 <= j < 286 or 306 <= j for _, j, _ in factors):
            assert loss < 0
        else:
            table[monomial] -= loss
    proposed = Counter()
    for c, term in graph.terms():
        proposed[tuple(sorted(term))] += c
    assert table == proposed, (table-proposed, proposed-table)
    assert len(graph.terms()) == 346
    print(len(table), 'distinct monomials in the retained rectangle')


def annotate(seq):
    # Pair from either end of every maximal alternating segment.
    out = [[x, 0, 0] for x in seq]
    i = 0
    while i < len(seq):
        j = i+1
        while j < len(seq) and {seq[j-1], seq[j]} == {0, 2}:
            j += 1
        for p, start in ((1, i), (2, i+(j-i) % 2)):
            for k in range(start, j-1, 2):
                out[k][p], out[k+1][p] = 1, -1
        i = j
    return tuple(map(tuple, out))


def samples():
    # For the component meeting each end use 0, 1 or 2 additional vertices.
    def ext(x, n):
        return [] if x == 1 else [2-x, x][:n]
    result = {}
    for word in product(range(3), repeat=7):
        for a, b in product(range(3), repeat=2):
            l, r = ext(word[0], a), ext(word[-1], b)
            seq = l[::-1]+list(word)+r
            path = annotate(seq)[len(l):len(l)+7]
            result[path] = seq, len(l)
    return result


def rows(paths, labels):
    words = samples()
    assert set(words) == set(paths) and len(words) == 10267
    rng = Random(271)
    total = 0
    for path, row in zip(paths, labels):
        seq, offset = words[path]
        # Exercise P lengths larger than 2 and both sides of the guard.
        gs = [rng.randrange(3) for _ in range(6)]+[1]+seq+[1]+[
            rng.randrange(3) for _ in range(6)]
        gs = [x if x != 2 else rng.randrange(2, 58) for x in gs]
        lo = offset+7
        for p, (bits, shifts) in enumerate(original.masks(gs)):
            for i, vertex in enumerate(path):
                if vertex[0] == 2:
                    assert shifts[lo+i] == vertex[1+p]
                if not vertex[0]:
                    assert bits[1][lo+i] == bool(vertex[p+1])
            for j in graph.masks():
                reach = graph.span(j)[1]
                at = lo+(reach if p else 6-reach)
                assert row[column(p, j)] == bits[j][at], (path, p, j, gs, at)
                total += 1
    print(total, 'individual bits in', len(words), 'decorated windows')


def audit():
    charges()
    paths, labels, moves, full, small, colors, edges, rename = graph.graph(True)
    assert (len(colors), len(small), len(rename), len(edges)) == (3423, 1868, 776, 2613)
    rows(paths, labels)
    for j, (i, k) in moves.items():
        table = {s[i:i+k]: r[j] for s, r in zip(paths, labels)}
        for s, r, (_, _, w) in zip(paths, labels, full):
            assert r[j] == table[s[i:i+k]] and w[j] == table[s[-k:]]
    actions = defaultdict(set)
    for u, v, w in small:
        actions[u].add((v, w))
    actual = defaultdict(set)
    for u, v, w in full:
        actual[u].add((colors[v], w))
    assert all(actual[u] == actions[c] for u, c in colors.items())
    # Propagate the previous zero-run test independently on all arcs.
    reverse = {v: divmod(u, 2) for u, v in rename.items()}
    used = set(small)
    for i, j, w in edges:
        a, x = reverse[i]
        b, y = reverse[j]
        assert w[8] == x*w[7]
        assert y == (w[3]-w[7] if w[3] else x)
        assert (a, b, w[:8]+bytes(1)+w[9:]) in used
    assert {i for i, _, _ in edges} == {j for _, j, _ in edges} == set(reverse)
    print(len(moves), 'translations,', len(colors), 'histories,', len(edges), 'arcs')


if __name__ == '__main__':
    audit()
