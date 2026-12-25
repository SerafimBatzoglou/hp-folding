"""Compare Lean's executable ordinary belts with mixed.assemble and branches.close."""
from itertools import accumulate, product
import os
from pathlib import Path
import random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import branches
import diagonal
import mixed


def cases():
    # Smallest turns and links, every possible cut and both word parities.
    m = [0, 2, 4, 6, 14, 16, 18, 20]
    for a, pad in product(range(42), (2, 3)):
        yield m, m, 1, 1, a, pad
    rng = random.Random(199500)
    for _ in range(144):
        n = rng.choice([8, 16, 24, 32])
        def marks():
            gaps = [2*rng.randrange(1, 6) for _ in range(n-1)]
            gaps[n//2-1] = 2*rng.randrange(4, 26)
            return list(accumulate(gaps, initial=0))
        x, y = marks(), marks()
        high, low = (2*rng.randrange(10)+1 for _ in range(2))
        size = x[-1]+y[-1]+high+low
        a = rng.choice([0, size, 2*size, rng.randrange(2*size)])
        yield x, y, high, low, a, rng.choice([2, 3])


def compare(case, result):
    x, y, high, low, a, pad = case
    n = len(x)
    def arm(xs, b):
        return mixed.assemble(([(t, None) for t in xs], 0), b, n//8)
    _, u, f, _ = arm(x, False)
    _, v, g, _ = arm(y, True)
    size = u+high+v+low
    stop = size-low
    cycle = f + list(branches.link(high, 1, 1)) + g[::-1] + list(branches.link(low, 0, 1))
    word = "H"*(size-pad)
    _, linear = branches.close(word, n//8, (a, a+u, f.copy(), 0),
                                (-a-stop, -a-u-high, g, 0))
    vals = list(map(int, result.split()))
    assert len(vals) == 3*(size+1+len(word))
    got = list(zip(vals[::3], vals[1::3], vals[2::3]))
    assert got[:size+1] == cycle + [cycle[0]] and got[size+1:] == linear, case
    assert len(set(cycle)) == size
    def adjacent(p, q):
        return sum(abs(i-j) for i, j in zip(p, q)) == 1
    assert all(adjacent(p, q) for p, q in zip(got[:size], got[1:size+1]))
    # Audit the edge sets independently, before and after the cut.
    cross = {(x[i], stop-y[j]) for i in range(1, n-1) if i != n//2
             for j in (i, i-1, n-1-i)}
    assert len(cross) == 3*(n-3)
    direct = [(p, q-1) for p, q in zip(x, x[1:]) if p+1 < q-1 and p != x[n//2-1]]
    direct += [(stop-q+1, stop-p) for p, q in zip(y, y[1:]) if p+1 < q-1 and p != y[n//2-1]]
    edges = cross.union(direct)
    assert len(edges) == len(cross)+len(direct)
    keep = set()
    for i, j in edges:
        assert i+1 < j and j+1 < i+size and adjacent(cycle[i], cycle[j])
        p, q = sorted(((a+i) % size, (a+j) % size))
        if q < len(word):
            assert p+1 < q and adjacent(linear[p], linear[q])
            keep.add((p, q))
    assert len(keep) <= diagonal.score(word, linear)
    return len(cycle), len(cross), len(direct), len(keep)


def run():
    tests = list(cases())
    data = "".join(" ".join(map(str, [len(x), hi, lo, a, pad, *x, *y]))+"\n"
                   for x, y, hi, lo, a, pad in tests)
    res = subprocess.run(["lake", "env", "lean", "-j2", "--run", "CheckWeave.lean"],
                         cwd=HERE, env={**os.environ, "LEAN_NUM_THREADS": "2"},
                         input=data, capture_output=True, text=True, check=True)
    out = res.stdout.splitlines()
    assert len(out) == len(tests)
    results = [compare(case, line) for case, line in zip(tests, out)]
    size, cross, direct, keep = map(sum, zip(*results))
    print(f"{len(tests)} belts matched, {size} cycle sites, {cross} cross-arm and "
          f"{direct} direct contacts, {keep} surviving padding removal")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("the regression requires assertions")
    run()
