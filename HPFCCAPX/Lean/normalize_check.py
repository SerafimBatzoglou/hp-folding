"""Explicit copies, real-degree equality wiring and two independent discrepancy counts."""
from pathlib import Path
from random import Random
from subprocess import run

from expander_check import BASE, D, query


def field(w, j):
    return (w >> (2*j)) & 3


def solve(m, n, w, t, a, x, d):
    reps = m//n+1
    vertices = [field(w, j) for j in range(2*m)]
    for k in range(n):
        vertices.extend([field(w, 2*m+k)]*reps)
    assert 3*m <= len(vertices) <= 4*m
    u = [field(a, j) % 3 for j in range(len(vertices))]
    fibers = [[i for i, v in enumerate(vertices) if v == j] for j in range(4)]
    labels = []
    for fiber in fibers:
        pop = [sum(u[i] == k for i in fiber) for k in range(3)]
        labels.append(pop.index(max(pop)))
    v = vertices[x]
    b = x ^ 1 if x < 2*m else x
    f, r = query(len(fibers[v]), fibers[v].index(x), d, False)
    y = fibers[v][f]

    def accepts(i, j, k):
        return bool((t >> (9*i + 3*j + k)) & 1)

    ok = x >= 2*m or x % 2 == 1 or accepts(x//2, u[x], u[b])
    changes = sum(u[i] != labels[j] for i, j in enumerate(vertices))
    mis = sum(not accepts(i, u[2*i], u[2*i+1]) for i in range(m))
    old = sum(not accepts(i, labels[vertices[2*i]], labels[vertices[2*i+1]]) for i in range(m))
    altered = 0
    for j in range(2*m, len(vertices)):
        k = (j-2*m)//reps
        base = 9*m+3*k
        altered += ((t >> (base+labels[vertices[j]])) ^ (t >> (base+u[j]))) & 1
    assert old <= mis + changes and altered <= changes
    return labels+[v, b, ok, y, r, u[x] == u[y], changes, mis, old, altered]


def main():
    rng = Random(502)
    cases = []
    for m, n in [(1, 1), (2, 2), (4, 3), (7, 1), (9, 4), (10, 10)]:
        for trial in range(2):
            w = rng.getrandbits(2*(2*m+n)) if trial else 0
            t = rng.getrandbits(9*m+3*n)
            size = 2*m+n*(m//n+1)
            a = rng.getrandbits(2*size)
            for x in range(size):
                cases.append((m, n, w, t, a, x, rng.randrange(BASE*D)))
    data = "".join(" ".join(map(str, c))+"\n" for c in cases)
    result = run(["lake", "env", "lean", "-M3500", "-DautoImplicit=false", "-DwarningAsError=true",
                  "--run", "NormalizeCheck.lean"], input=data, stdout=-1, text=True, check=True,
                 cwd=Path(__file__).resolve().parent)
    rows = result.stdout.splitlines()
    assert len(rows) == len(cases)
    for c, row in zip(cases, rows):
        expected = [str(x).lower() for x in solve(*c)]
        assert row.split() == expected, (c, row, expected)
    print(len(cases), "copy addresses in 12 systems, checking both port families and all labels")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
