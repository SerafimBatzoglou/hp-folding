"""All coarsenings of three opposite run pairs. See THREE_RUNS.md."""

from itertools import combinations
from reflect_runs import runs
from segments import optimize as fixed, draw as draw_fixed
from sparse import realize
from strip import link, score, switch
from weighted import optimize


def balanced(blocks):
    out = [a[:] for a in blocks]
    counts = [sum(map(len, out[p::2])) for p in range(2)]
    extra = abs(counts[0] - counts[1])
    for i in range(int(counts[1] > counts[0]), len(out), 2):
        remove = min(len(out[i]) - 1, extra)
        if remove:
            del out[i][-remove:]
            extra -= remove
    assert not extra
    return out


def schedules(blocks):
    r = len(blocks) // 2
    for t in range(1, r + 1):
        # Divide r-t pairs of spare runs among 2t arcs by stars and bars.
        for bars in combinations(range(r + t - 1), 2 * t - 1):
            gaps = [b - a - 1 for a, b in zip((-1,) + bars, bars + (r + t - 1,))]
            for s in range(2 * r):
                groups = []
                left, right = s, s - 1
                for a, b in zip(gaps[::2], gaps[1::2]):
                    u = [p for k in range(a + 1) for p in blocks[(left + 2*k) % (2*r)]]
                    v = [p for k in range(b + 1) for p in reversed(blocks[(right - 2*k) % (2*r)])]
                    groups.append((u, v))
                    left += 2 * a + 1
                    right -= 2 * b + 1
                assert left - right == 2 * r + 1
                yield groups


def parallel(n, groups):
    """Join groups, deleting their first slot after the first group."""
    N = n + 2 + n % 2
    pairs, moves = [], []
    val = 0
    for k, (a, b) in enumerate(groups):
        if k:
            a, b = a[1:], b[1:]
        if not a or not b:
            continue
        if pairs:
            i, j = pairs[-1]
            d, e = (a[0] - i) % N, (j - b[0]) % N
            assert d % 2 == e % 2 and min(d, e) >= 3
            moves.append(switch(d, e) if d % 2 else link(d, e, 0))
        pairs.append((a[0], b[0]))
        x = [(j - i) % N for i, j in zip(a, a[1:])]
        y = [(i - j) % N for i, j in zip(b, b[1:])]
        bonus, steps = optimize(x, y)
        val += 1 + bonus
        for i, j, op in steps:
            moves.append(op)
            pairs.append((a[i], b[j]))
    val -= sum(abs(i - j) == 1 for i, j in pairs)
    return val, pairs, moves


def aligned(groups):
    """Avoid a unit cap using surplus sites on the longer arm."""
    pairs = []
    for k, (a, b) in enumerate(groups):
        q = min(len(a), len(b))
        i = min(len(a) - q, 1) if not k else 0
        j = min(len(b) - q, 1) if not k else 0
        pairs.extend(zip(a[i : i + q], b[j : j + q]))
    return pairs


def choices(n, groups):
    yield True, fixed(n, aligned(groups))
    yield False, parallel(n, groups)
    if len(groups) == 1:
        a, b = groups[0]
        if len(a) > 2:
            yield False, parallel(n, [(a[1:-1], b)])
        if len(b) > 2:
            yield False, parallel(n, [(a, b[1:-1])])


def three_runs(word):
    blocks = runs([i for i, c in enumerate(word) if c == "H"])
    if len(blocks) != 6:
        return None
    blocks = balanced(blocks)
    if sum(map(len, blocks[::2])) <= 16:
        return None  # Already covered by the small-minority theorem.
    n = len(word)
    kind, (value, pairs, moves) = max(
        (item for plan in schedules(blocks) for item in choices(n, plan)),
        key=lambda item: item[1][0],
    )
    walk = (draw_fixed if kind else realize)(n, pairs, moves)
    assert score(word, walk) >= value
    return walk
