"""Independent integer checks for the surplus and flag inequalities.

Run from Lean/ with python3 audit_surplus.py. The independent computation
uses the paper's matrix credit and explicit long counts. It scans flag
pairs directly, with no square-root cap, concavity shortcut or cubic tail.
"""
from itertools import product
from audit_units import bound
from check_inner_counts import parts


INDICES = [66, 75, 84, 85, 93, 94, 102, 111, 112, 120, 121, 129, 130,
           138, 139, 147, 148, 157, 159]


def matrices(q):
    checked = 0
    for X, Y in product(parts(q), repeat=2):
        f, c, i, A = X
        g, d, j, B = Y
        for z in range(max(0, c + d + f + i + g + j - q), min(f + i, g + j) + 1):
            for h in range(max(0, g + j - z - A, f + i - z - B),
                           min(f, g, g + j - z, f + i - z) + 1):
                for n in range(max(0, d - A), f + 1):
                    for m in range(max(0, c - B), g + 1):
                        G = bound(q, X, Y, z, h, (n, m))
                        assert G is not None
                        I = min(q - A - n, q - B - m)
                        assert 4 * q * (q + 1) + (3 * q - 20) * (A + B) <= 8 * G + 24 * I
                        v = min(q - f - c, q - g - d)
                        if v > 0:
                            assert v * (v - 2) <= G
                        checked += 1
    return checked


def check(c, W):
    m, T = (c - 1) // 2, 2 * W - 1
    old = new = tried = 0
    for N, L in {(m, c // 2), (c // 2, m)}:
        for b in range((L + 1) // 2, L + 1):
            k, y = 2 * b - L, L - b
            for a in range(max(b, (N + 1) // 2), N + 1):
                x = N - a
                D = 2 * a * (L + 2 * b - T) - 4 * b * b
                J = N * L + 2 * m + 2 * a * b - T * (a + b)
                if D > 4 * L or J > 74:
                    continue
                for u in range(max(0, (D + 3) // 4), 2 * m + 1):
                    tried += 1
                    if 96 * J > 448 * u - 7 * u * u:
                        continue
                    R = 12 * u - 3 * J
                    q = (u + 1) // 2
                    if q * q > R + 9 or q >= 3 and q * (q - 3) > R:
                        continue
                    K = 2 * u - J + 2 * m
                    prior = fresh = a == b
                    i = 0
                    while i <= 3 or i * (i - 3) <= K or 2 * i * (i - 2) <= R:
                        for j in range(i + 1):
                            left, right = max(0, x - k - i), max(0, x - k - j)
                            base = D - 4 * u - 2 * x + max(0, k - i) * max(0, k - j) + i * j
                            if 2 * base + min(4 * left * right, y * left) <= 0:
                                prior |= i * (i - 3) <= K
                                fresh |= i <= 2 or 2 * i * (i - 2) <= R
                        i += 1
                    old += prior
                    new += fresh and (q < 7 or q * (q + 1) <= R)
    assert new == 0, (c, W, new)
    return tried, old, new


if __name__ == "__main__":
    assert __debug__
    thresholds = {}
    for size in range(61, 901):
        thresholds.setdefault((69 * size + 199) // 200, size)
    tasks = [(c, W) for W, c in thresholds.items()]
    results = [check(*tasks[idx]) for idx in INDICES]
    print("tried, prior, remaining", [sum(row) for row in zip(*results)], flush=True)
    print("actual long profiles through q=12", sum(matrices(q) for q in range(13)))
