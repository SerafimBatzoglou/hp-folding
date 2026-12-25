"""Independent partition and physical-word tests for the shared excess bound."""

from collections import Counter, defaultdict
from bisect import bisect_right
from audit_bin_pair import partitions
from audit_whole_units import heads


def packed(E, H):
    return [E] if not H else [H] * (E // H) + [E % H]


def shared(E, H, C, u):
    if 0 < H < C:
        v, z = divmod(u, C - H)
        rest = E - (v + 1) * H - u
        if rest >= 0:
            return [C] * v + [H + z] + packed(rest, H)
    return packed(E, C)


def excess(s, h):
    return sum(max(i - h, 0) for i in s)


def counts(s, t):
    return sum(min(t, i) for i in s)


def partitions_test(stats):
    for n in range(1, 16):
        for parts in partitions(n, n):
            peeled = [x - 1 for x in parts]
            total = sum(peeled)
            for h in range(1, parts[0] + 2):
                H = h - 1
                for u in (excess(parts, h), excess(parts, h) + 1):
                    assert n <= h * len(parts) + u
                    assert excess(peeled, H) <= u
                    for C in {parts[0] - 1, parts[0] + 1}:
                        for E in range(total + 1):
                            candidate = shared(E, H, C, u)
                            assert sum(candidate) == E
                            for t in range(C + 2):
                                lower = counts(candidate, t)
                                assert lower <= counts(peeled, t)
                                stats["thresholds"] += 1
                                if lower > counts(packed(E, C), t):
                                    stats["strict improvement"] += 1


def physical(x, y, sign, stats):
    if not x or not y:
        return
    A = heads(sorted(sign * i for i in x))
    B = sorted(-i for i in heads(sorted(-sign * i for i in y)))
    mids = {sign * i + 1 for i in y if sign * i not in B}
    assert all(i + 1 in B for i in mids)
    singleton = len(y) - 2 * len(mids)
    centers = set()
    for i in x:
        if i - 2 not in centers:
            centers.add(i)
    U = defaultdict(set)
    V = defaultdict(set)
    for i in x:
        if i - 1 not in y and i + 1 not in y:
            U[B[bisect_right(B, sign * i) % len(B)]].add(i)
    for i in y:
        if i - 1 not in x and i + 1 not in x:
            V[A[bisect_right(A, sign * i) - 1]].add(sign * i)
    missed = sum(len(xs - centers) for xs in U.values())
    h = max((len(xs & centers) for xs in U.values()), default=0)
    k = max(
        (sum(i - 1 in ys or i + 1 in ys for i in mids) for ys in V.values()), default=0
    )
    assert excess(map(len, U.values()), h) <= missed
    assert excess(map(len, V.values()), 2 * k) <= singleton
    stats["physical readings"] += 1
    stats["several heavy bins"] += sum(len(ys) > 2 * k for ys in V.values()) >= 2


if __name__ == "__main__":
    assert __debug__
    stats = Counter()
    partitions_test(stats)
    for mask in range(1 << 14):
        x = [i for i in range(0, 14, 2) if mask >> i & 1]
        y = [i for i in range(1, 14, 2) if mask >> i & 1]
        for sign in (1, -1):
            physical(x, y, sign, stats)
            physical(y, x, sign, stats)
    print(stats)
