"""Optimize both endpoint choices on circular runs of size one and two."""

from reflect_runs import runs
from segments import draw, options
from strip import score


def reduce_runs(blocks):
    """Trim the majority side to at most one more H, without emptying a run."""
    x, y = (sum(map(len, blocks[p::2])) for p in range(2))
    trim = max(0, abs(x - y) - 1)
    result = list(blocks)
    for i in range(int(x < y), len(blocks), 2):
        if trim and len(blocks[i]) == 2:
            result[i] = blocks[i][:1]
            trim -= 1
    assert not trim
    return result


def slots(blocks, s):
    layers = []
    r = len(blocks) // 2
    for k in range(r):
        x, y = blocks[(s + k) % (2 * r)], blocks[(s - k - 1) % (2 * r)][::-1]
        if len(x) == len(y) == 2:
            layers.extend([(pair,) for pair in zip(x, y)])
        else:
            layers.append(tuple((i, j) for i in x for j in y))
    return layers


def optimize(n, layers):
    N = n + 2 + n % 2
    best, trace = {}, {}
    for a, b in layers[0]:
        best[0, a, b, True] = int(abs(a - b) != 1)
    for t, layer in enumerate(layers):
        for i, j in layer:
            for free in [True, False]:
                state = (t, i, j, free)
                if state not in best:
                    continue
                for u in range(t + 1, min(t + 4, len(layers))):
                    for a, b in layers[u]:
                        d, e = (a - i) % N, (j - b) % N
                        for f, extra, code in options(d, e, free):
                            key = (u, a, b, f)
                            value = best[state] + int(abs(a - b) != 1) + extra
                            if value > best.get(key, -1):
                                best[key] = value
                                trace[key] = (state, code)
    key = max((z for z in best if z[0] == len(layers) - 1), key=best.get)
    value = best[key]
    pairs, labels = [key[1:3]], []
    while key in trace:
        key, code = trace[key]
        pairs.append(key[1:3])
        labels.append(code)
    return value, pairs[::-1], labels[::-1]


def two_runs(word):
    blocks = runs([i for i, c in enumerate(word) if c == "H"])
    if not blocks or any(len(a) > 2 for a in blocks):
        return None
    blocks = reduce_runs(blocks)
    value, pairs, labels = max(
        (optimize(len(word), slots(blocks, s)) for s in range(len(blocks))),
        key=lambda t: t[0],
    )
    walk = draw(len(word), pairs, labels)
    assert score(word, walk) >= value
    return walk
