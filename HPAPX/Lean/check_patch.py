"""Read the actual Lean tables and reconstruct the glued graph from scratch."""
import ast
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import re


def tables():
    data = Path(__file__).with_name("CubicHP").joinpath("Torus.lean").read_text()
    return {name: ast.literal_eval(body) for name, body in re.findall(
        r"def (\w+) .*?:=\s+!(\[.*?\])", data, flags=re.S)}


def triangles(edges):
    adj = defaultdict(set)
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    faces = {(a, b, c) for a, b in edges if a[0] == 0 and b[0] == 1 for c in adj[a] & adj[b]}
    return faces, max(map(len, adj.values()))


def counts(faces):
    return Counter(e for f in faces for e in combinations(f, 2))


def check(triples, chosen, n):
    tab = tables()
    edges = set()
    active = []
    idle = []
    for t, triple in enumerate(triples):
        def vertex(c, i):
            if i < 6:
                return (c, "inside", t, i)
            h, b = divmod(i-6, 2)
            return (c, "rim", h, triple[h], b)

        local = {}
        for k, (a, b) in zip(("ab", "ac", "bc"), combinations(range(3), 2)):
            local[k] = [(vertex(a, x), vertex(b, y)) for x, y in tab[k]]
            edges.update(local[k])

        def face(i, j, k):
            a, c = local["ac"][i]
            aa, b = local["ab"][j]
            bb, cc = local["bc"][k]
            assert a == aa and b == bb and c == cc
            return (a, b, c)

        active.append({face(i, tab["vab"][i], tab["vbc"][i]) for i in range(33)})
        idle.append({face(i, i, i) for i in range(27)})

    faces, degree = triangles(edges)
    assert degree <= 36
    assert faces == set().union(*active, *idle) and len(faces) == 60*len(triples)
    g = 27*len(triples) + 6*n
    by_type = Counter((x[0], y[0]) for x, y in edges)
    assert len(by_type) == 3 and set(by_type.values()) == {g}
    perfect = set().union(*(active[t] if t in chosen else idle[t] for t in range(len(triples))))
    assert counts(perfect) == Counter(edges)
    assert {t for t, block in enumerate(active) if block <= perfect} == chosen
    for removed in perfect:
        small = perfect - {removed}
        decoded = {t for t, block in enumerate(active) if block <= small}
        assert n - len(decoded) <= 1
        assert all(len({triples[t][h] for t in decoded}) == len(decoded) for h in range(3))
    print(f"{len(triples)} gadgets, degree {degree}, {g} edges per type, "
          f"{len(faces)} triangles, {len(perfect)} single deletions")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check([(0, 0, 0)]*6, {0}, 1)
    check(list(product(range(2), repeat=3)), {0, 7}, 2)
    check([(i, (i+j)%5, (i+2*j)%5) for i, j in product(range(5), repeat=2)],
          {5*i for i in range(5)}, 5)
