"""Reflect parity runs, choosing arbitrary short edges and paired partners."""

from reflect_runs import runs
from sparse import realize
from strip import score, switch
from weighted import optimize


def payment(x, a, y, b):
    """Six times the guaranteed additional score. x,y count gaps, a,b long gaps."""
    q = min(x, y)
    return max(
        3 * min(2 * x + a, 2 * y + b),
        4 * min(2 * x + a - b, 2 * y + b - a),
        6 * (2 * q - a - b),
        6 * (q - a) + 3 * min(q, 2 * (y - b)),
        6 * (q - b) + 3 * min(q, 2 * (x - a)),
        6 * min(x + a, y - b),
        6 * min(y + b, x - a),
    )


def gaps(n, a, direction):
    return [(direction * (j - i)) % n for i, j in zip(a, a[1:])]


def profile(n, a, direction):
    return len(a) - 1, sum(d > 2 for d in gaps(n, a, direction))


def retain(n, a, direction, q):
    """Select q+1 sites retaining as many of the first short edges as promised."""
    kept = set()
    for i, d in enumerate(gaps(n, a, direction)):
        if d == 2 and len(kept | {i, i + 1}) <= q + 1:
            kept.update((i, i + 1))
    for i in range(len(a)):
        if len(kept) == q + 1:
            break
        kept.add(i)
    return [a[i] for i in sorted(kept)]


def partners(n, a, b, direction):
    """Choose one b site per short a gap and a consecutive short pair per long one."""
    selected = b[:1]
    y = gaps(n, b, -direction)
    j = 0
    for d in gaps(n, a, direction):
        if j == len(y):
            break
        if d == 2:
            j += 1
            selected.append(b[j])
        else:
            k = j + 1
            while k < len(y) and y[k] > 2:
                k += 1
            if k == len(y):
                selected.append(b[j + 1])
                break
            selected.extend(b[k:k + 2])
            j = k + 1
    return selected


def block(n, a, b):
    q = min(len(a), len(b)) - 1
    choices = [
        (a, b),
        (a[:q+1], retain(n, b, -1, q)),
        (retain(n, a, 1, q), b[:q+1]),
        (a, partners(n, a, b, 1)),
        (partners(n, b, a, -1), b),
    ]
    best = -1
    for u, v in choices:
        z, steps = optimize(gaps(n, u, 1), gaps(n, v, -1))
        if z > best:
            best = z
            pairs = [(u[0], v[0])] + [(u[i], v[j]) for i, j, _ in steps]
            moves = [op for _, _, op in steps]
    assert 6 * best >= payment(*profile(n, a, 1), *profile(n, b, -1))
    return 1 + best, pairs, moves


def estimate(n, parts):
    data = [profile(n, a, 1) for a in parts]
    r = len(parts) // 2
    return max(
        (6 * r + sum(payment(*data[s+k], *data[s-k-1]) for k in range(r)), s)
        for s in range(r)
    )


def fold(word, parts, s):
    n = len(word) + 2 + len(word) % 2
    pairs, moves, total = [], [], 0
    for k in range(len(parts) // 2):
        a, b = parts[s+k], parts[s-k-1][::-1]
        v, pp, mm = block(n, a, b)
        if pairs:
            d = (pp[0][0] - pairs[-1][0]) % n
            e = (pairs[-1][1] - pp[0][1]) % n
            assert min(d, e) >= 3 and d % 2 == e % 2 == 1
            moves.append(switch(d, e))
        pairs.extend(pp)
        moves.extend(mm)
        total += v
    walk = realize(len(word), pairs, moves)
    assert score(word, walk) >= total
    return walk


def selection(word):
    # Remove H's immediately following an H. If run sizes are >=2,
    # this removes at most the first site in each run.
    sites = [i for i, c in enumerate(word) if c == "H" and (i == 0 or word[i-1] == "P")]
    return runs(sites)


def reflected_groups(word):
    parts = selection(word)
    if not parts:
        return [(i, 0) for i in range(len(word))]
    value, s = estimate(len(word) + 2 + len(word) % 2, parts)
    walk = fold(word, parts, s)
    assert 6 * score(word, walk) >= value
    return walk
