"""Finite checks of two proposals in TESTER_PLAN. No tester theorem is assumed."""
from itertools import product
from random import Random


def tables():
    # The three checks on every table on the subsets of a three-element alphabet.
    n = 8
    A = range(n)
    passing = []
    for f in product(range(2), repeat=n):
        add = sum(f[x ^ y] != f[x] ^ f[y] for x in A for y in A)
        comp = sum(f[x ^ 7] == f[x] for x in A)
        mul = sum(f[z ^ (x & y)] ^ f[z] != f[x] & f[y] for x in A for y in A for z in A)
        g = []
        for x in A:
            ones = sum(f[x ^ y] != f[y] for y in A)
            assert n*min(ones, n-ones) <= 2*add
            g.append(int(2*ones > n))
        assert sum(f[x] != g[x] for x in A)*n <= 2*add
        if 6*add < n*n:
            assert all(g[x ^ y] == g[x] ^ g[y] for x in A for y in A)
            defects = sum(g[x & y] != g[x] & g[y] for x in A for y in A)
            assert defects == 0 or 4*defects >= n*n
        if 64*add < n*n and 64*comp < n and 64*mul < n**3:
            passing.append(f)
    assert set(passing) == {tuple((x >> j) & 1 for x in A) for j in range(3)}
    return 2**n


def walks():
    # A looped four-cycle. Ports are signed unit steps or a loop.
    vertices, ports, s, T = range(4), (-1, 0, 1), 3, 3
    d = len(ports)
    rng = Random(2731)
    short = [p for i in range(T) for p in product(ports, repeat=i)]
    trials = 60
    for _ in range(trials):
        opinion = {(v, p): rng.randrange(s) for v in vertices for p in short}
        votes = [[0]*s for v in vertices]
        for v in vertices:
            for path in short:
                answer = opinion[v, path]
                target = (v+sum(path)) % len(vertices)
                votes[target][answer] += d**(T-1-len(path))
        assert all(sum(row) == T*d**(T-1) for row in votes)
        popular = [max(row) for row in votes]
        bad = {(v, a) for v in vertices for a in ports if rng.randrange(2)}
        predicted = sum(popular[v]*popular[(v+a) % len(vertices)] for v, a in bad)
        assert predicted*s*s >= len(bad)*(T*d**(T-1))**2
        decoded = [row.index(max(row)) for row in votes]
        hits = 0
        for h in range(1, 2*T):
            for path in product(ports, repeat=h):
                for start in vertices:
                    end = (start+sum(path)) % len(vertices)
                    v = start
                    for j, a in enumerate(path):
                        w = (v+a) % len(vertices)
                        if (v, a) in bad and j < T and h-j-1 < T:
                            left = opinion[start, path[:j]]
                            right = opinion[end, tuple(-x for x in reversed(path[j+1:]))]
                            if (left, right) == (decoded[v], decoded[w]):
                                hits += d**(2*T-1-h)
                        v = w
        assert hits == predicted
    return trials


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print(tables(), "truth tables,", walks(), "independent opinion and edge sets")
