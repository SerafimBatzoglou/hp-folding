"""Run reflections with arbitrary unit spacings between colors."""

from reflect_runs import runs
from sparse import realize
from strip import link, score, switch, zig


def plan(blocks, s):
    r = len(blocks) // 2
    # For every facing pair, keep both extreme H's in each run.
    groups = []
    for k in range(r):
        a, b = blocks[s + k], blocks[(s - 1 - k) % (2 * r)][::-1]
        q = min(len(a), len(b))
        assert q >= 2
        groups.append(list(zip(a[: q - 1], b[: q - 1])) + [(a[-1], b[-1])])

    def mixed(k):
        i, j = groups[k - 1][-1]
        x, y = groups[k][0]
        return (x == i + 1) != (y == j - 1)

    cap_cost = sum(abs(i - j) == 1 for i, j in (groups[0][0], groups[-1][-1]))
    value = sum(map(len, groups)) - cap_cost
    pairs, labels = [], []
    start = 0
    for stop in range(1, r + 1):
        if stop < r and mixed(stop):
            continue
        # The segment [start, stop) consists of mixed switches only.
        value += 1
        for k in range(start, stop):
            block = groups[k]
            odd = (k - start) % 2
            if odd and k + 1 < stop:
                block = block[:-1]  # Both outgoing advances are now >= 3.
            if pairs:
                labels.append("B" if odd else "P")
            pairs.extend(block)
            for t in range(1, len(block)):
                use_z = k + 1 == stop and not odd and t == 1
                labels.append("Z" if use_z else "L")
        start = stop
    return value, pairs, labels


def draw(n, pairs, labels):
    N = n + 2 + n % 2
    free = 3
    moves = []
    assert len(pairs) == len(labels) + 1
    for (i, j), (x, y), action in zip(pairs, pairs[1:], labels):
        d, e = (x - i) % N, (j - y) % N
        assert d % 2 == e % 2 == int(action in "PB")
        if action == "L":
            op = link(d, e, free)
        elif action == "Z":
            assert free == 3
            op = zig(d, e)
        elif action == "P":
            assert (d == 1) == (e == 1)
            op = switch(d, e)
        else:
            assert free == 3 and (d == 1) != (e == 1)
            op = switch(d, e)
        free = op.free
        moves.append(op)
    return realize(n, pairs, moves)


def mixed_runs(word):
    blocks = runs([i for i, c in enumerate(word) if c == "H"])
    if not blocks or any(len(a) < 2 for a in blocks):
        return None
    value, pairs, labels = max(
        (plan(blocks, s) for s in range(len(blocks) // 2)), key=lambda t: t[0]
    )
    walk = draw(len(word), pairs, labels)
    assert score(word, walk) >= value
    return walk
