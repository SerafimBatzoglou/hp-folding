"""Independent finite stress tests for CHANNEL_PROOF.md. No Lean imports."""
from collections import Counter
from itertools import combinations, product

from turn_windows import windows


def walks(depth):
    # Three black sites evolve by independent plus/minus unit moves.
    # Drop collisions but impose no order restriction.
    states = Counter({(-2, 0, 2): 1})
    for _ in range(depth):
        after = Counter()
        for row, count in states.items():
            for delta in product((-1, 1), repeat=3):
                a, b, c = new = tuple(x + d for x, d in zip(row, delta))
                if len(set(new)) == 3:
                    assert a + 2 <= b and b + 2 <= c
                    after[new] += count
        states = after
    return sum(states.values())


def partial_maps(n, pad):
    # Every increasing relation matching zero comes from matching two
    # subsets of equal size, with zero at the same rank.
    total = both = missed_tip = missed_source = 0
    domain = range(-n - pad, n + pad + 1)
    core = set(range(-n, n + 1))
    for size in range(1, len(domain) + 1):
        subsets = [s for s in combinations(domain, size) if 0 in s]
        for xs, ys in product(subsets, repeat=2):
            if xs.index(0) != ys.index(0):
                continue
            total += 1
            f = dict(zip(xs, ys))
            g = dict(zip(ys, xs))
            if core.issubset(xs) and core.issubset(ys):
                both += 1
                assert all(f[i] == g[i] == i for i in core)
            elif core.issubset(xs):
                missed_tip += any(f[i] != i for i in core)
            elif core.issubset(ys):
                missed_source += any(g[i] != i for i in core)
    assert both and missed_tip and missed_source
    return total, both, missed_tip, missed_source


def cuts():
    count = drift = 0
    for n in range(1, 10):
        for offset in (-1, 0, 1):
            for bonds in windows(n, offset):
                through = [(i, j) for (s, i), (t, j) in bonds
                           if s != t and 0 <= i < n and 0 <= j < n]
                for (i, j), (a, b) in combinations(through, 2):
                    count += 1
                    assert a - i == b - j
                    drift += i != j
    assert drift
    return count, drift


if __name__ == "__main__":
    print("collision-free signed walks of depth 12", walks(12))
    print("maps, covered both ends, failures with missing tips or sources",
          *partial_maps(3, 2))
    print("through pairs, including with nonzero shift", *cuts())
