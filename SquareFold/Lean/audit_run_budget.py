"""Recheck the run budget by enumerating the original integer variables.

No inferred isolation cutoff or flag endpoint reduction is used. A
surviving numerical tuple would invalidate this particular exclusion.
"""
from itertools import product


INDICES = [48, 57, 64, 67, 73, 74, 76, 82, 83, 91, 92, 100, 101, 103,
           109, 110, 118, 119, 127, 128]


def expense(x, y, k, i, j):
    l, r = max(0, x - k - i), max(0, x - k - j)
    return 2 * (max(0, k - i) * max(0, k - j) + i * j) + min(4 * l * r, y * l)


def unequal_survives(q, I, u, x, y, W, N, L, cap, K):
    # Enumerate the numbers of long marks and fully marked long doubles
    # directly. No slope, rounded quotient or inferred long-mark limit.
    if q < 7:
        return True
    E = N - u + I
    H = max(e for e in range(W)
            if e + min(y, max((e + 1) // 2, e - x)) < W)
    for lam in range(q - I + 1):
        F = L - u + q - lam
        h = min(H, F - cap)
        Z = min(E, F)
        if 0 <= h and H <= min(E, cap):
            Z = max(Z, E + h + min(h, E - H))
        if q * (q + 1) > 3 * K - 6 * Z + 6 * I:
            continue
        free = max(0, y - q)
        for n in range(lam + 1):
            bonus = max(0, n * free - n - free)
            cost = 4 * q * (q + 1) + (3 * q - 20) * (lam - n) + 8 * bonus
            if cost <= 4 * (3 * K - 6 * Z + 6 * I):
                return True
    return False


def verify(c, W, depth=False, priority=False, demand=False, unequal=False, check=None):
    m, T = (c - 1) // 2, 2 * W - 1
    counts = [0, 0, 0, 0]
    for N, L in {(m, c // 2), (c // 2, m)}:
        for b in range((L + 1) // 2, L + 1):
            y, k = L - b, 2 * b - L
            for a in range(max(b, (N + 1) // 2), N + 1):
                x = N - a
                # Directly maximize the possible bin length on each side.
                cap = W - 1
                if priority:
                    assert W <= m
                    cap = max(e for v0 in (x, y) for e in range(W)
                              if e + min(v0, (e + 1) // 2) < W)
                    cap = max(cap, (m + 1) // 2)
                D = 2 * a * (L + 2 * b - T) - 4 * b * b
                J = N * L + 2 * m + 2 * a * b - T * (a + b)
                if D > 4 * L or J > 74:
                    continue
                for u in range(max(0, (D + 3) // 4), 2 * m + 1):
                    if 96 * J > 448 * u - 7 * u * u:
                        continue
                    R = 12 * u - 3 * J
                    if u >= 13 and u * u + 2 * u > 4 * R:
                        continue
                    counts[0] += 1
                    # Find the smallest i passing with any smaller flag count.
                    first = 0 if a == b else None
                    for i in range(u + 1):
                        if first is not None or i > 2 and 2 * i * (i - 2) > R:
                            break
                        for j in range(i + 1):
                            if 2 * (D - 4 * u - 2 * x) + expense(x, y, k, i, j) <= 0:
                                first = i
                                break
                    if first is None:
                        continue
                    counts[1] += 1
                    for q in range((u + 1) // 2, u + 1):
                        if q >= 7 and q * (q + 1) > R:
                            continue
                        for I in range(q + 1):
                            counts[2] += 1
                            # Recompute the upper bound on twice G from the actual u.
                            bound = R - 6 * I
                            if m - u + I > cap:
                                bound = min(bound, 8 * u - 2 * J - 4 * I)
                            if depth or priority:
                                # Z from the two isolation totals and the run cap.
                                r = m - u + I
                                z = max(0, r, 3 * r - 2 * cap)
                                bound = min(bound, 3 * (2 * u - J + 2 * m) - 6 * z)
                                if bound < q * (q - 3):
                                    continue
                            if demand:
                                if a > b and D > 4 * (u - I):
                                    continue
                                K = 2 * u - J + 2 * m
                                if r > cap and K <= 2 * r + 6 * cap + 6:
                                    bound = min(bound, 2 * (K - (4 * r - 2 * cap - 2)))
                            if q >= 7:
                                need = 4 * q * (q + 1) + (3 * q - 20) * max(0, q - 2 * I)
                                if need > 4 * (bound + 6 * I):
                                    continue
                            if unequal and not unequal_survives(q, I, u, x, y, W, N, L, cap, K):
                                continue
                            counts[3] += 1
                            if check and first <= q - I and (first <= 2 or 2 * first * (first - 2) <= bound):
                                check(N, L, W, a, b, D, q, I, first, u, cap, 2 * u - J + 2 * m)
                                continue
                            assert first > q - I or (first > 2 and 2 * first * (first - 2) > bound), (
                                c, W, N, L, b, a, u, q, I, first, bound)
    return counts


def compositions(total):
    if not total:
        yield ()
        return
    for a in range(1, total + 1):
        for tail in compositions(total - a):
            yield (a,) + tail


def test_partition():
    parts = [x for n in range(1, 10) for x in compositions(n)]
    count = marked = 0
    for x, y in product(parts, repeat=2):
        z = sum(min(i, j) for i in x for j in y)
        e, f, p, q = sum(x), sum(y), len(x), len(y)
        assert z >= p * q + min(e - p, f - q)
        if p >= 2 and q >= 2:
            assert 2 * z - p * q >= 2 * min(e, f)
        M = max(*x, *y)
        h = min(M, min(e, f) - M)
        if h >= 0:
            assert z >= M + 3 * h
        for r in range(1 + min(e, f, 2 * M)):
            assert z >= 3 * r - 2 * M
        for r in range(M + 1, min(e, f) + 1):
            # Choose the smallest cap satisfying the ordinary bill condition.
            lower = max(M, (2 * z + 2 * p * q - 2 * r - 6 + 5) // 6)
            if lower < r:
                assert 2 * z - p * q >= 4 * r - 2 * lower - 2
                marked += 1
        count += 1
    return count, marked


if __name__ == "__main__":
    assert __debug__
    tasks = {}
    for c in range(61, 901):
        tasks.setdefault((69 * c + 199) // 200, c)
    requests = [(c, W) for W, c in tasks.items()]
    results = [verify(*requests[idx]) for idx in INDICES]
    print("edge inventories, after flags, isolation trials, before joint flag check",
          [sum(column) for column in zip(*results)], flush=True)
    depth = [89, 90, 98, 99, 108, 137]
    results = [verify(*requests[idx], depth=True) for idx in depth]
    print("same counts for the six depth tests",
          [sum(column) for column in zip(*results)], flush=True)
    priority = [46, 47, 53, 54, 55, 56, 60, 62, 63, 65, 69,
                70, 71, 72, 78, 79, 80, 81, 88]
    results = [verify(*requests[idx], priority=True) for idx in priority]
    print("same counts for the priority tests",
          [sum(column) for column in zip(*results)], flush=True)
    demand = [37, 38, 44, 51, 61]
    results = [verify(*requests[idx], priority=True, demand=True) for idx in demand]
    print("same counts for the occupied-center and marked-bin tests",
          [sum(column) for column in zip(*results)], flush=True)
    unequal = [28, 45]
    results = [verify(*requests[idx], priority=True, demand=True, unequal=True) for idx in unequal]
    print("same counts for the unequal isolation tests",
          [sum(column) for column in zip(*results)], flush=True)
    print("ordered pairs of positive compositions, eligible marked tests", test_partition())
