"""Exact replay of the emitted Lean cubic using the original proof's independent coordinates."""
import re
from ast import literal_eval
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path

import merge_cubic as old

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parents[1]/"HP3D"
source = (ROOT/"CompactMergeData.lean").read_text()
vectors = {int(i): literal_eval(raw) for i, raw in
           re.findall(r"def f(\d+) : Form := readVector (\[.*?\])", source)}
assert len(vectors) == 46 and all(len(row) == 12 for row in vectors.values())
planes = [old.forms([int(i == j) for i in range(12)]) for j in range(12)]
den = []
for i in range(12):
    assert vectors[i] == [int(i == j) for j in range(12)]
for j, col in enumerate(zip(*planes, strict=True)):
    k = next(i for i, x in enumerate(col) if x)
    factor = Q(vectors[12+j][k], col[k])
    assert factor > 0 and list(col) == [x/factor for x in vectors[12+j]]
    den.append(factor)
scale = int(re.search(r"def scale : ℕ := (\d+)", source)[1])
terms = [tuple(map(int, t)) for t in re.findall(r"\(\(f(\d+),f(\d+),f(\d+)\),(-?\d+)\)", source)]
weights = literal_eval(source.split("def weights : List Deduction :=")[1].split("end HP3D")[0].strip())
pairs = list(combinations_with_replacement(range(12), 2))
assert len(terms) == 25 and len(weights) == 240
for (c, i, j, k), row in zip(weights, old.FILE.read_text().splitlines(), strict=True):
    a, b, w = map(int, row.split())
    assert pairs[a] == (i, j) and k == b+12
    assert c >= 0 and Q(c, scale)*den[b] == Q(w*(1 if i == j else 2), 10**10)


def cubic(t):
    q = [t.count(i) for i in range(12)]
    x = [sum(a*b for a, b in zip(q, vectors[i], strict=True)) for i in range(46)]
    assert Q(sum(c*x[i]*x[j]*x[k] for i, j, k, c in terms), scale) == old.value(q)


for triple in combinations_with_replacement(range(12), 3):
    cubic(triple)
ordered = dict.fromkeys(product(range(12), repeat=3), 0)
mag = 0
for i, j, k, c in terms + [(i, j, k, -c) for c, i, j, k in weights]:
    mag += 6*abs(c)*max(map(abs, vectors[i]))*max(map(abs, vectors[j]))*max(map(abs, vectors[k]))
    sparse = [[(s, x) for s, x in enumerate(vectors[t]) if x] for t in (i, j, k)]
    for (r, x), (s, y), (t, z) in product(*sparse):
        for key in permutations((r, s, t)):
            ordered[key] += c*x*y*z
assert mag < 2**95
low = Q(min(ordered.values()), 6*scale)
assert low > Q(1, 10000)
print("Matched all 25 summands, 9 planes, 240 weights. Checked 364 cubic evaluations.")
print(len(ordered), "ordered coefficients, bound bits", mag.bit_length(), "minimum normalized", low)
