"""Integer verifier for the switch table and the remaining length orders."""

from collections import Counter
from itertools import product
from math import comb, gcd
from subprocess import check_output

# Scores here are in quarters only for the table, potentials and inequalities.
# Coordinates of a DP value are (unrestricted output, clear output).
A = ((2, -1, -1, 0), (2, 2, -1, 1), (2, -1, 2, 1), (3, -2, -2, 1))
START = ((-2, -4), (-2, -1), (-2, -1), (-2, -4))
END = ((0, -4), (0, -3), (0, -3), (2, -2))
NEG = -float("inf")
DEAD = (NEG, NEG)


def add(a, d):
    return a[0] + d, a[1] + d


def best(*values):
    return tuple(map(max, zip(*values)))


def even(a):
    v, c = a
    return max(v, c + 1), c


def long_odd(a):
    v, c = a
    return max(v, c + 2), v


def odd(a, mask):
    if not mask:
        return long_odd(a)
    if mask == 3:
        return a[0], a[0]
    return a[1] + 1, NEG


def advance(state, kind, mask):
    # High bit for the left arm. A length bit means size two.
    first = state[mask]
    if kind == 3:
        # Two slots. Either use both or skip the first in an odd jump.
        full = best(even(first), add(state[4], -1))
        skipped = add(long_odd(first), -1)
    else:
        # One slot. If the arms are unequal we may use the later H instead.
        late = state[mask & ~kind]
        full = best(first, late)
        skipped = best(add(state[5], -1), add(state[6], -2))
    out = []
    for following in range(4):
        if kind == 1 or kind == 2:
            retain = best(odd(first, following & ~kind), odd(late, following))
        else:
            retain = odd(full, following)
        out.append(best(retain, skipped))
    out.extend((long_odd(full), even(full), DEAD if kind == 3 else state[4]))
    gain = full[0]
    assert gain > NEG
    # If the inside cap is unit, the earlier H in a long arm avoids the cost.
    cap = max(-1, first[0] - gain) if kind in (1, 2) else -1
    return gain, tuple(add(v, -gain) for v in out), cap


def graph():
    root = ((0, 0),) * 3 + ((-1, -1), DEAD, DEAD, DEAD)
    ids, states = {}, []

    def index(t):
        if t not in ids:
            ids[t] = len(states)
            states.append(t)
        return ids[t]

    initial = []
    for kind, p in product(range(4), range(2)):
        w, u, _ = advance(root, kind, 3 * p)
        initial.append((index(u), 4 * w - A[kind][3 * p] - START[kind][p]))
    arcs = []
    for state in states:
        for k, m in product(range(4), repeat=2):
            w, u, cap = advance(state, k, m)
            arcs.append((index(state), index(u), 4 * w - A[k][m], k, cap))
    return initial, arcs, len(states)


def certify():
    initial, arcs, n = graph()
    potential = [None] * n
    for j, w in initial:
        if potential[j] is None or w < potential[j]:
            potential[j] = w
    for _ in range(n):
        old = potential.copy()
        for i, j, w, _, _ in arcs:
            if potential[i] is None:
                continue
            if potential[j] is None or potential[j] > potential[i] + w:
                potential[j] = potential[i] + w
        if potential == old:
            break
    assert all(isinstance(q, int) for q in potential)
    assert all(potential[j] <= w for j, w in initial)
    for i, j, w, k, cap in arcs:
        assert potential[j] <= potential[i] + w
        for p in (0, 1):
            assert potential[i] + w + 4 * cap * p >= END[k][p]
    print("states, arcs, terminal inequalities", n, len(arcs), 2 * len(arcs))


def passes(r, a, b, goal):
    # Minimize over the counts of marked boundaries for one orientation.
    for p in range(r + 1):
        for c in range(max(0, a + p - r), min(a, p) + 1):
            vmin, vmax = max(0, b + p - r), min(b, p)
            # Piecewise affine in d with at most two interior breakpoints.
            for d in {vmin, vmax, c, a + b - c - r + p}:
                if not vmin <= d <= vmax:
                    continue
                x, y = r - a - p + c, r - b - p + d
                u, v = p - c, p - d
                f, h = a - c, b - d
                weight = (
                    2 * x * y - x * v - y * u
                    + 2 * (x * b + a * y) - u * h - v * f + u * d + v * c
                    + 3 * f * h - 2 * (f * d + c * h) + c * d
                )
                ends = (
                    -2 * (r - p) + 2 * max(0, f + h - r + p)
                    - 8 * p + 4 * (c + d) - 6 * min(c, d)
                )
                if 4 * (r * r + a * b) + weight + ends <= 4 * r * (goal - 1):
                    return False
    return True


def residual():
    for r in range(9, 130):
        cost = 2 * min(
            3 * l * (l - 1) - 4 * l * (r - l) - 12 * (r - l)
            for l in range(r + 1)
        )
        for a in range(max(17 - r, 0), r + 1):
            for b in (a, a + 1):
                if b > r:
                    continue
                goal = (6 * (r + a) + 3 + 3 * (b - a) + 7) // 8
                if 12 * (r * r + a * b) + cost > 12 * r * (goal - 1):
                    continue
                if not passes(r, a, b, goal):
                    yield r, a, b, goal


def orders():
    # Keep b size-two runs on one side and no more than two on the other.
    cases = list(residual())
    print("residual triples", len(cases))
    tests = set()
    for r, a, b, g in cases:
        keep = 2 if (r, b, g) in {(11, 6, 14), (12, 5, 14), (13, 4, 14), (15, 6, 17)} else 1
        if (r >= g and (r, b) != (14, 3)) or (r, b, g) in {(13, 5, 14), (17, 6, 18), (20, 5, 20)}:
            keep = 0
        assert keep <= a
        tests.add((r, b, keep, g))
    tests = sorted(tests)
    request = "".join("%d %d %d %d\n" % t for t in tests)
    rows = check_output([".scratch/two"], input=request, text=True).splitlines()
    assert len(tests) == len(rows)
    counts = Counter()
    for t, line in zip(tests, rows):
        r, b, k, g = t
        *key, words, nodes = map(int, line.split())
        assert tuple(key) == t
        necklaces = sum(
            comb(r // d, b // d)
            for shift in range(r)
            if b % (d := r // gcd(shift, r)) == 0
        ) // r
        assert words == necklaces * comb(r, k)
        counts.update(orders=words, nodes=nodes)
    print("tests", len(tests), counts)


if __name__ == "__main__":
    certify()
    orders()
