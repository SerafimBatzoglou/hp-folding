"""Exhaust all two-block cuts on small circles, independently of Lean."""
from itertools import combinations, combinations_with_replacement


def tight(s, n):
    return all(min(y-x, n-y+x) >= 4 for x, y in combinations(sorted(s), 2))


def test(n):
    sites = list(range(0, n, 2))
    sets = [s for r in range(1, len(sites)+1)
            for s in combinations(sites, r) if tight(s, n)]
    trials = wrap = touching = overlap = 0
    for V in sets:
        if len(V) < 2:
            continue
        v = V + (V[0] + n,)
        for U in sets:
            # Centers may equal midpoints. Lift to start at the first token.
            u = [x if x >= v[0] else x+n for x in U]
            for i, j, k, l in combinations_with_replacement(range(len(v)), 4):
                if i == j or k == l:
                    continue
                a, c, d, e = map(v.__getitem__, (i, j, k, l))
                blocks = []
                for x, y in ((a, c), (d, e)):
                    kept = sorted(z for z in u if x+4 <= z <= y-4)
                    assert sum(x <= z < y for z in u) - len(kept) <= 2
                    blocks.append(kept)
                middle = [z for z in V if c <= z <= d]
                end = sorted(z+n if z <= a else z for z in V if z <= a or z >= e)
                assert len(middle) == k-j+1 and len(end) == len(V)+i+1-l
                drawn = blocks[0] + middle + blocks[1] + end
                assert drawn == sorted(drawn) and tight(drawn, n)
                trials += 1
                wrap += l == len(V)
                touching += j == k
                overlap += bool(set(U).intersection(V))
    return trials, wrap, touching, overlap


if __name__ == '__main__':
    for n in (12, 14, 16, 18):
        print(n, *test(n))
