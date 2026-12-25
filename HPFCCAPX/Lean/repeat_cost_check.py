"""Cross-check Lean against explicit Python occurrence lists and disjoint copies."""
from collections import Counter
from pathlib import Path
import subprocess


def expected():
    for n in [1, 2, 4, 10, 19]:
        for k in range(4):
            groups = [[] for _ in range(7)]
            for j in range(3*n):
                i, d = divmod(j, 3)
                z = ((k*(i+3)*d + k*i)//2) % 7
                groups[z].append(j)
            rows = {}
            for z, group in enumerate(groups):
                for rank, (old, new) in enumerate(zip(group, group[1:] + group[:1])):
                    rows[old] = ("occ", n, k, old, z, rank, new, old)
            yield from (rows[j] for j in range(3*n))
    for r in [0, 1]:
        for k in range(5):
            sizes = [(3*i+k) % 5 for i in range(4)]
            names = [(2*i+k) % 4 + 1 for i in range(4)]
            # At r = 0 only exponent zero contributes. Nat.div x 0 is zero.
            costs = [s if i == 0 or r == 1 else 0 for i, s in enumerate(sizes)]
            budget = 4**r + sum(costs)
            copies = [1 + (budget // z if z else 0) for z in costs]
            vs, es, rows = [], [], []
            for i, count in enumerate(copies):
                for j in range(count):
                    ids = []
                    for x in range(names[i]):
                        ids.append(len(vs))
                        rows.append(("name", r, k, i, j, x, len(vs), len(vs)))
                        vs.append((i, j, x))
                    for x in range(sizes[i]):
                        endpoints = []
                        for d in range(3):
                            endpoints.extend([ids[(x + 2*d + i) % len(ids)],
                                              ids[(3*x + d + k) % len(ids)]])
                        rows.append(("edge", r, k, i, j, x, len(es), *endpoints))
                        es.append((i, j, x))
            yield "size", r, k, len(es), len(vs)
            yield from rows


if __name__ == "__main__":
    rows = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "RepeatCostCheck.lean"],
        cwd=Path(__file__).parent, text=True,
    )
    counts = Counter()
    for line, row in zip(rows.splitlines(), expected(), strict=True):
        if line != " ".join(map(str, row)):
            raise ValueError((line, row))
        counts[row[0]] += 1
    print(sum(counts.values()), dict(counts))
