"""Shorten long H blocks for pairing, then draw their full lengths."""

import re
from ledger import count, draw
from sparse import realize
from strip import score


def block_value(n):
    return int(n == 2) if n < 4 else n // 2 - 3 - n % 2


def balance(word):
    h = [word[p::2].count("H") for p in (0, 1)]
    p = int(h[1] > h[0])
    excess = abs(h[0] - h[1])
    out = list(word)
    blocks = [b for b in re.finditer("H+", word)
              if b.start() % 2 == p and len(b[0]) % 2]
    # Prefer to shorten a nonsingleton, gaining one in the block value.
    for b in sorted(blocks, key=lambda b: len(b[0]) == 1)[:excess]:
        out[b.start()] = "P"
    assert len(blocks) >= excess
    return "".join(out)


def inventory(word):
    return sum(block_value(len(b[0])) for b in re.finditer("H+", word)) - sum(
        word[i:i+3] == "HPH" for i in range(len(word))
    )


def compress(w):
    # A cut rank is the number of retained H sites preceding the cut.
    seq = []
    centers = {}
    for b in re.finditer("H+", w):
        k = max(0, len(b[0]) // 2 - 2)
        if k:
            centers[len(seq) + 2] = k
        seq.extend(range(b.start(), b.start() + min(2, len(b[0]))))
        seq.extend(range(b.start() + 2 + 2*k, b.end()))
    return seq, centers


def cuts(seq, centers):
    m = len(seq) // 2
    edges = {i for i in range(1, len(seq))
             if seq[i] - seq[i-1] == 1 or i in centers}
    banned = {i + s for i in centers for s in (-1, 1)}

    def gain(i):
        if i in edges:
            return -3 + 2 * ((i-1 in edges) + (i+1 in edges))
        return int(i > 0 and seq[i] - seq[i-1] == 2)

    for i in range(m):
        if i not in banned and i + m not in banned:
            yield gain(i) + gain(i + m), i


def orientations(seq, cut):
    h = seq[cut:] + seq[:cut]
    m = len(h) // 2
    for p in (0, 1):
        a = [i for i in h[:m] if i % 2 == p]
        b = [j for j in reversed(h[m:]) if j % 2 != p]
        assert len(a) == len(b)
        yield list(zip(a, b))


def drawing(word, pairs):
    if not pairs:
        return [(i, 0) for i in range(len(word))]
    circle = word + "P" * (2 + len(word) % 2)
    n = len(circle)
    _, plan = count(circle, pairs)
    moves = [
        draw((k - i) % n, (j - l) % n, code)
        for ((i, j), (k, l), code) in zip(pairs, pairs[1:], plan)
    ]
    return realize(len(word), pairs, moves)


def expand(word):
    w = balance(word)
    seq, centers = compress(w)
    if not seq:
        return [(i, 0) for i in range(len(word))]
    gain, cut = max(cuts(seq, centers))
    assert gain >= -3
    v = max((drawing(word, p) for p in orientations(seq, cut)),
            key=lambda v: score(word, v))
    assert 4 * score(word, v) >= 3 * (w.count("H") // 2) + inventory(w) - 4 + gain
    return v
