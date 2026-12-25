"""Independent checks for weighted cuts, bin counts, and the mass and sparse tables.

For the numerical audit use exact totals from each edge count, then
scan the part counts instead of applying the wide-row and rectangle inequalities.
"""
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import lru_cache, partial
from audit_whole_units import doubles, heads
from audit_paired import check
from audit_run_budget import verify


@lru_cache(None)
def packed(total, cap, parts):
    assert parts <= total <= parts * cap
    # Start with all singletons, then fill one column at a time.
    result = [1] * parts
    total -= parts
    for i in range(parts):
        extra = min(total, cap - 1)
        result[i] += extra
        total -= extra
        if not total:
            break
    return tuple(result)


@lru_cache(None)
def fixed(E, F, h, c, p, q):
    return sum(min(i, j) for i in packed(E, h, p) for j in packed(F, c, q))


stats = Counter()


def by_parts(E, F, a, b, x, y, W, q, l, r, B, M, *, pair_limit=None, small_marks=False,
             reverse_gap=False):
    stats["mark tuples"] += 1
    if q + 2 > y:
        stats['few free doubles'] += 1
    if q < 7:
        stats["below seven"] += 1
    L, k = b + y, b - y
    # Every retained double is disjoint from pairs used by two-bond Y's.
    if 2 * x < q - l:
        return -1
    remaining = max(d for d in range(x + 1) if 2 * (x - d) >= q - l)
    h = max(i for i in range(W) if i + min(y, i - remaining) < W)
    c = M
    if 3 * x <= W and (2 * (a // 2) >= W + k + 2 or
                       2 * a + x >= 2 * (W + k + 3)):
        c = min(c, 2 * W - 1 - L - x)
    if small_marks and min(E, F) == 0:
        # Actual empty arm gives no pairs of runs. Use only the posted bill.
        stats["empty isolation"] += 1
        return 8*B
    assert min(E, F, h, c) > 0, (E, F, h, c, a, b, x, y, q, l, r, B)
    p0, q0 = (E+h-1) // h, (F+c-1) // c
    least = fixed(E, F, h, c, p0, q0)
    assert small_marks or q >= 7 or B < 2 * least
    if B < 2 * (least + p0 * q0):
        return -1
    # If the elementary matrix bound already excludes this tuple, no
    # part count scan is needed. Otherwise enumerate both counts exactly.
    if 12 * B - 24 * least < 4 * q * (q - 3):
        return 12 * B - 24 * least
    best = -1
    ordinary = B
    if pair_limit is not None:
        # Only the ordinary bill can exploit the singleton count.
        ordinary -= max(0, a + b - (a - x) * (b - y))
        stats["odd-cut saving"] += ordinary != B
    for p in range(p0, min(E, (B // 2 - least) // q0) + 1):
        if pair_limit is not None and p == 2 and 2 * y >= W and E - x > pair_limit(W, y):
            stats["excluded two bins"] += 1
            continue
        for s in range(q0, min(F, p + l + r, (B // 2 - least) // p) + 1):
            if reverse_gap and 2*(p-s) > 2*b-F:
                stats["reverse gap exclusions"] += 1
                continue
            stats["part counts"] += 1
            z = fixed(E, F, h, c, p, s)
            if 2 * (z + p * s) <= ordinary:
                best = max(best, 8 * (B - 2 * z + p * s))
    return best


def physical(x, y):
    # x and y are in increasing physical coordinates in the chosen reading.
    if not x or not y:
        return
    stats["readings"] += 1
    xs = tuple(i for i in x if i - 1 not in y and i + 1 not in y)
    ys = tuple(j for j in y if j - 1 not in x and j + 1 not in x)
    hx = heads(x)
    hy = [-i for i in reversed(heads(tuple(-j for j in reversed(y))))]
    P = len({hy[bisect_right(hy, i) % len(hy)] for i in xs})
    Q = len({hx[bisect_left(hx, j) - 1] for j in ys})
    q = sum(i - 1 in y for i in x)
    l = sum(i - 1 in y and i - 2 not in x for i in x)
    r = sum(i - 1 in y and i + 1 not in y for i in x)
    assert 2 * (doubles(x) - doubles(xs)) >= q - l
    if q >= sum(i + 1 in y for i in x):
        assert Q <= P + l + r
        stats["tight bin bound"] += Q == P + l + r and Q > P
    weights = [sum(1 for z in x if h <= z and
                   (i+1 == len(hx) or z < hx[i+1])) + 1 for i, h in enumerate(hx)]
    assert sum(weights) == len(x) + len(hx)
    if sum(weights) >= 4:
        for start in range(len(hx)):
            rot = weights[start:] + weights[:start]
            diff = min(abs(sum(rot) - 2 * sum(rot[:i])) for i in range(len(rot)))
            assert diff <= 3
            stats["weighted cuts"] += 1
            stats["tight cuts"] += diff == 3


if __name__ == "__main__":
    assert __debug__
    for n in range(15):
        for mask in range(1 << n):
            stats["words"] += 1
            for sign in (-1, 1):
                a, b = [tuple(sorted(sign*i for i in range(color, n, 2) if mask >> i & 1))
                        for color in range(2)]
                physical(a, b)
                physical(b, a)
    print(dict(stats), flush=True)
    stats.clear()
    for c, W in [(105, 37), (108, 38), (111, 39), (114, 40), (125, 44), (128, 45), (145, 51), (148, 52)]:
        print(c, verify(c, W, priority=True, demand=True,
                        check=partial(check, mass=by_parts)), dict(stats), flush=True)
        stats.clear()
