"""Compare actual emitted binary verifications with a coordinate-set oracle."""
import sys
from collections import Counter
from itertools import combinations

counts = Counter()
stream = iter(sys.stdin)


def score(n, w, mask):
    sites = [(0, 0, 0)] if n else []
    for k in range(n-1):
        code = (mask >> (3*k)) & 7
        axis = {0: 0, 2: 1, 1: 2}.get(code & 3)
        if axis is None:
            return "-"
        z = list(sites[-1])
        z[axis] += -1 if code & 4 else 1
        sites.append(tuple(z))
    if len(set(sites)) != n:
        return "-"
    h = [i for i in range(n) if (w >> i) & 1]
    return str(sum(j > i+1 and sum(abs(a-b) for a, b in zip(sites[i], sites[j])) == 1
                   for i, j in combinations(h, 2)))


for n in range(6):
    for w in (range(1 << n) if n < 5 else [0, 17, 21, 31]):
        a, b, emitted = next(stream).split()
        assert int(a) == n and int(b) == w
        expected = "".join(score(n, w, k) for k in range(1 << (3*max(n-1, 0))))
        assert expected == emitted, (n, w)
        counts.update(emitted)
assert next(stream, None) is None
print(f"{sum(counts.values())} candidates, {counts['-']} invalid, "
      f"{sum(counts.values())-counts['-']} feasible, {counts['1']} with one HH contact")
