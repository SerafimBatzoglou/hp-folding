"""Independent paired-charge audit. Use actual edge and flag counts.

Test the two marked totals by direct counting of feasible long doubles.
Enumerate unordered parts because run sums ignore their order.
"""
from audit_run_budget import verify


INDICES = [26, 27, 33, 34, 35, 36, 40, 41, 42, 43, 49, 50, 52, 58, 59, 68]


def check(N, L, W, a, b, D, q, I, first, u, M, B, *, blocks=False, mass=None):
    assert a > b
    x, y = N - a, L - b
    H = max(e for e in range(W) if e + min(y, max((e + 1) // 2, e - x)) < W)
    assert H <= M and (mass is not None or (q >= 7 and q + 2 <= y))
    for r in range(first, q - I + 1):
        for l in range(q - I + 1):
            if max(l, r) != q - I or D > 4 * (u - q + l):
                continue
            E, F = N + q - r - u, L + q - l - u
            R = min(E, F)
            Z = max(R, E) if F >= H else R
            if E >= H and F >= M:
                h = min(H, F - M)
                Z = max(Z, E + h + min(E - H, h))
            ceiling = 12 * B - 24 * Z
            if E > H and F > M:
                ceiling = min(ceiling, 8 * (B - 2 * R))
            if R > M:
                # Try every smaller high estimate in ascending order.
                for high in range(R, max(E, F) + 1):
                    if B + 6 * high <= 8 * R + 6 * M + 6:
                        ceiling = min(ceiling, 8 * (B - 2 * (R + high - M - 1)))
            if blocks:
                # Count overlaps column by column in the two fullest partitions.
                # Use the input populations and unit counts directly.
                k, cap = 2 * b - L, M
                if 3 * x <= W and 2 * ((W + k + 3) // 2) <= a:
                    cap = min(cap, 2 * W + 1 - L - x)
                assert min(cap, H, E, F) > 0
                z = sum((E // H + (E % H >= j)) * (F // cap + (F % cap >= j))
                        for j in range(1, min(cap, H) + 1))
                ceiling = min(ceiling, 12 * B - 24 * z)
            if mass:
                ceiling = min(ceiling, mass(E, F, a, b, x, y, W, q, l, r, B, M))
                if q < 7:
                    assert ceiling < 0
                    continue
            # Each long double uses an additional mark, on either side.
            for n in range(min(l, q - l) + 1):
                for other in range(min(r, q - r) + 1):
                    free = max(0, y - q)
                    spare = max(0, n * free - n - free)
                    price = (4 * q * (q - 1) - 8 * I +
                             (3 * q - 12) * (l - n + r - other) + 8 * spare)
                    if price > ceiling:
                        continue
                    A, B1 = l - n, r - other
                    # Retain the exact imbalance loss, then enumerate f,c,i.
                    price += q * (A + B1) - (A - B1)**2
                    if l <= r:
                        price += 4 * A
                    else:
                        price += 4 * B1
                    for full in range(n, (q - A) // 2 + 1):
                        vacant = max(0, x - q + full)
                        marked = max(other, r - (2 * b - L))
                        supplement = max(0, vacant * marked - vacant - marked)
                        for short in range(q - A - 2 * full + 1):
                            alone = q - A - 2 * full - short
                            # Evaluate the short charge directly. Since the Y short
                            # count is at most l, the signed square is at least
                            # the square of this positive part.
                            if short > r:
                                continue
                            floor = (price + 8 * (short * (r - 1) + alone + supplement)
                                     + max(0, alone - short - l)**2)
                            if floor > ceiling:
                                continue
                            # Assign each long X mark to a singleton or a double.
                            # A marked singleton is a hit outside the x doubles.
                            for doubles in range(n, min(l, x) + 1):
                                singles = l - doubles
                                if singles > 2 * a - N:
                                    continue
                                unused = x - (q - full - singles)
                                if unused < 0:
                                    continue
                                left = max(0, doubles * free - doubles - free)
                                right = max(0, unused * marked - unused - marked)
                                cost = floor + 8 * (left + right - spare - supplement)
                                assert cost > ceiling, (N, L, W, a, b, u, q, I, l, r, n,
                                                        other, full, short, cost, ceiling)


def partitions(n, lower=1):
    if n == 0:
        yield ()
    for i in range(lower, n + 1):
        for t in partitions(n - i, i):
            yield (i,) + t


def marked():
    parts = [t for n in range(1, 16) for t in partitions(n)]
    eligible = tight = 0
    for x in parts:
        for y in parts:
            E, F, H, M = sum(x), sum(y), max(x), max(x + y)
            Z = sum(min(i, j) for i in x for j in y)
            if F >= H:
                assert Z >= E
            R = min(E, F)
            prod = len(x) * len(y)
            # Minimal allowed M, including its room requirement.
            M = max(M, (2 * (Z + prod) + 6 * max(E, F) - 8 * R - 6 + 5) // 6)
            if R > M:
                slack = 2 * Z - prod - 2 * (E + F - M - 1)
                assert slack >= 0, (x, y)
                eligible += 1
                tight += slack == 0
    return len(parts)**2, eligible, tight


if __name__ == "__main__":
    assert __debug__
    table = {}
    for c in range(61, 901):
        table.setdefault((69 * c + 199) // 200, c)
    requests = [(c, W) for W, c in table.items()]
    results = [verify(*requests[idx], priority=True, demand=True, check=check)
               for idx in INDICES]
    print("before flags, after flags, isolation trials, before joint flag check",
          [sum(column) for column in zip(*results)], flush=True)
    cases = [24, 31, 32, 39]
    from functools import partial
    conditional = [verify(*requests[idx], priority=True, demand=True,
                          check=partial(check, blocks=True)) for idx in cases]
    print("assuming the block cap", [sum(column) for column in zip(*conditional)], flush=True)
    # At 25 the direct assignment of marks to singles or doubles
    # automatically enforces the mark capacity used in SoloPrice.
    print("whole-unit cap with mark capacity", verify(*requests[25], priority=True,
          demand=True, check=partial(check, blocks=True)), flush=True)
    print("partition pairs, room condition, exact equalities", marked())

    # Minimize over actual partitions using their exact maxima, then
    # allow any larger pair of caps. No concentration identity is used
    # to form the reference table.
    from collections import defaultdict
    best = defaultdict(lambda: 10**6)
    tested = 0
    for E in range(13):
        for F in range(13):
            for x in partitions(E):
                for y in partitions(F):
                    key = max(x, default=1), max(y, default=1)
                    best[key] = min(best[key], sum(min(i, j) for i in x for j in y))
            for H in range(1, 9):
                for M in range(1, 9):
                    optimal = min(best[h, m] for h in range(1, H+1) for m in range(1, M+1))
                    xs = [H] * (E // H) + [E % H]
                    ys = [M] * (F // M) + [F % M]
                    assert sum(min(i, j) for i in xs for j in ys) == optimal
                    tested += 1
            best.clear()
    print("exact minima with independent caps", tested)
