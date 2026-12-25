"""Compare actual reversal, plurality, endpoints, failures and counts against direct path enumeration."""
from itertools import product
from pathlib import Path
from random import Random
from subprocess import run

from opinion_check import trace


def graph():
    rot = {e: e for e in product(range(4), range(3))}
    for i, j in [(0, 4), (1, 5), (3, 8), (7, 9), (10, 11)]:
        a, b = divmod(i, 3), divmod(j, 3)
        rot[a], rot[b] = b, a
    return rot


def main():
    rng = Random(831)
    rot = graph()
    short = [p for n in range(3) for p in product(range(3), repeat=n)]
    cases = []
    expected = []
    for z in range(12):
        truth = [rng.randrange(3) for _ in range(4)]
        reports, votes, word = {}, [[0]*3 for _ in range(4)], 0
        for x, (index, path) in product(range(4), enumerate(short)):
            v = trace(rot, x, path)[0][-1]
            i = truth[v] if z < 3 else rng.randrange(4)
            word |= i << (2*(13*x+index))
            reports[x, path] = i % 3
            votes[v][i % 3] += 3**(2-len(path))
        labels = [row.index(max(row)) for row in votes]
        bits = 0 if z == 3 else rng.getrandbits(108)

        def place(e, i, j):
            return 9*(3*e[0]+e[1])+3*i+j

        if z < 3:
            assert labels == truth
            for e in rot:
                bits |= 1 << place(e, truth[e[0]], truth[rot[e][0]])

        def fail(e, i, j):
            return not (bits >> place(e, i, j)) & 1

        bad = {e for e in rot if fail(e, labels[e[0]], labels[rot[e][0]])}
        for x, h in product(range(4), range(1, 6)):
            for k in [0, 728, rng.randrange(729)]:
                p = tuple((k//3**i) % 3 for i in reversed(range(6)))
                stops, back = trace(rot, x, p)
                reject = False
                y = 0
                for a in range(max(h-3, 0), min(h, 3)):
                    i = reports[x, p[:a]]
                    j = reports[stops[h], tuple(back[a+1:h][::-1])]
                    e = stops[a], p[a]
                    reject |= fail(e, i, j)
                    y += e in bad and (i, j) == (labels[e[0]], labels[rot[e][0]])
                total = sum(e in bad for e in zip(stops, p))
                assert y <= total and (not y or reject)
                if z < 3:
                    assert not reject
                cases.append((word, bits, x, h-1, k))
                expected.append(labels+[stops[h], str(reject).lower(), y, 1, total, 1])
    data = "".join(" ".join(map(str, c))+"\n" for c in cases)
    result = run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                  "--run", "PowerCheck.lean"], input=data, stdout=-1, text=True, check=True,
                 cwd=Path(__file__).resolve().parent)
    rows = result.stdout.splitlines()
    assert len(rows) == len(cases)
    for c, row, out in zip(cases, rows, expected):
        assert row.split() == list(map(str, out)), (c, row, out)
    print(len(rows), "Lean queries with 4 decoded labels, endpoints, rejection and both counts")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
