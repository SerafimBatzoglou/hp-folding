"""Independent-length parity runs, including singletons. See SEGMENTS.md."""

from reflect_runs import runs
from sparse import realize
from strip import Move, link, mirror, path, score, switch, zig


def anchors(blocks, s):
    """Reserve disjoint switches that must keep both unit advances."""
    r = len(blocks) // 2
    marks = [a[0] == blocks[i - 1][-1] + 1 for i, a in enumerate(blocks)]
    types = ["-"]
    for k in range(1, r):
        types.append("GMU"[marks[s + k] + marks[s - k]])
    keep = set()
    k = 1
    while k < r:
        if types[k] != "U":
            k += 1
            continue
        end = k
        while end + 1 < r and types[end + 1] == "U":
            end += 1
        keep.add(end)
        keep.update(range(k, end - 1, 2))
        k = end + 1

    pairs = []
    for k in range(r):
        x = blocks[s + k]
        y = blocks[(s - k - 1) % (2 * r)][::-1]
        q = min(len(x), len(y))
        if q == 1:
            t = -1 if k + 1 in keep else 0
            pairs.append((x[t], y[t]))
        else:
            pairs.extend(zip(x[: q - 1], y[: q - 1]))
            pairs.append((x[-1], y[-1]))
    cost = marks[s] + marks[s + r]
    low12 = 12 * (len(pairs) - cost) + 6 * types.count("G") - 4 * types.count("M")
    return low12, pairs


def options(d, e, clear):
    if d % 2 == 0:
        yield clear or min(d, e) >= 4, 0, "L"
        if clear:
            yield False, 1, "Z"
    else:
        if (d == 1) == (e == 1):
            yield True, 0, "P"
        if clear and max(d, e) >= 3:
            yield False, int(d >= 3) + int(e >= 3), "B"


def optimize(n, pairs):
    """Keep both extreme rungs. Skip at most two rungs in any one step."""
    N = n + 2 + n % 2
    a, b = pairs[0]
    best = {(0, True): int(abs(a - b) != 1)}
    trace = {}
    for t, (i, j) in enumerate(pairs):
        for f in (False, True):
            prev = (t, f)
            if prev not in best:
                continue
            for u in range(t + 1, min(t + 4, len(pairs))):
                x, y = pairs[u]
                d, e = (x - i) % N, (j - y) % N
                for g, plus, label in options(d, e, f):
                    key = (u, g)
                    v = best[prev] + int(abs(x - y) != 1) + plus
                    if v > best.get(key, -1):
                        best[key] = v
                        trace[key] = (prev, label)
    key = max(((len(pairs) - 1, f) for f in (False, True)), key=lambda t: best.get(t, -1))
    value = best[key]
    sub, moves = [pairs[key[0]]], []
    while key in trace:
        key, label = trace[key]
        sub.append(pairs[key[0]])
        moves.append(label)
    return value, sub[::-1], moves[::-1]


def draw(n, pairs, labels):
    N = n + 2 + n % 2
    free = 3
    schedule = []

    def low(d):
        t = (d - 1) // 2
        return path((0, 0), (-t, 0), (-t, 1), (0, 1))

    for (i, j), (x, y), label in zip(pairs, pairs[1:], labels):
        d, e = (x - i) % N, (j - y) % N
        assert d % 2 == e % 2 == int(label in "PB")
        if label == "P":
            assert (d == 1) == (e == 1)
            op = switch(d, e)
        elif label == "L":
            op = link(d, e, free)
        else:
            assert free == 3
            op = zig(d, e) if label == "Z" else Move(low(d), mirror(low(e)), 0, "B")
        free = op.free
        schedule.append(op)
    return realize(n, pairs, schedule)


def segments(word):
    blocks = runs([i for i, c in enumerate(word) if c == "H"])
    if not blocks:
        return None
    best = None
    for s in range(len(blocks) // 2):
        low, pairs = anchors(blocks, s)
        result = optimize(len(word), pairs)
        assert 12 * result[0] >= low
        if best is None or result[0] > best[0]:
            best = result
    value, sub, moves = best
    walk = draw(len(word), sub, moves)
    assert score(word, walk) >= value
    return walk
