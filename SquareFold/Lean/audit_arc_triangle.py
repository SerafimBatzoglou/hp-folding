"""Directly test all six charges on the three pairs, including ties."""
from collections import Counter
from itertools import product


def passes(x, y, u, v, top):
    return max(min(u, x+y), min(v, x+y), min(x, u+v), min(y, u+v),
               min(x, u)+min(y, v), min(x, v)+min(y, u)) <= top


def check(top, low, high):
    counts = Counter()
    peaks = {}
    # Beyond twice the match bound, every pair has sum at most
    # top. Summing the three such inequalities already suffices.
    assert low*3 >= 4*top and 2*high <= 3*top
    for n in range(low, 2*top+1):
        # Larger individual sizes already fail a single charge.
        pairs = {(x, y): {u for u in range(n+1) if passes(x, y, u, n-u, top)}
                 for x, y in product(range(top+1), repeat=2)}
        best = 0
        for x, y, z in product(range(top+1), repeat=3):
            for u in pairs[x, y]:
                for v in pairs[y, z]:
                    w = n-u-v
                    if w not in pairs[z, x]:
                        continue
                    best = max(best, x+y+z)
                    counts['admissible'] += 1
                    counts['empty arc'] += min(u, v, w) == 0
                    assert x+y+z+min(n, high) <= 3*top
        peaks[n] = best
    assert all(peaks[n]+n == 3*top for n in range(low, high+1))
    print(counts, peaks)


if __name__ == '__main__':
    assert __debug__
    check(11, 15, 16)
    check(15, 20, 21)
