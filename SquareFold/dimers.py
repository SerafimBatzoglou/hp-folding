"""Use isolated HH pairs to earn extra contacts in the two arms."""

from sparse import ceiling, realize, groups, sparse
from alignment import steps, optimize
from math import isqrt
from star import star
from strip import score


def arrange(pairs, hs):
    old = {3: (1, "")}
    i, j = pairs[0]
    for a, b in pairs[1:]:
        new = {}
        for free, (credit, s) in old.items():
            for f, r, k in steps(i, j, a, b, free, hs):
                new[f] = max(new.get(f, (-1, "")), (credit + 1 + r, s + k))
        if not new:
            return -1, ""
        i, j = a, b
        old = new
    value, s = max(old.values())
    return (
        value
        - int(abs(pairs[0][0] - pairs[0][1]) == 1)
        - int(len(pairs) > 1 and abs(i - j) == 1),
        s,
    )


def options(seq):
    m = len(seq) // 2
    ring = seq + seq
    for i in range(2 * m):
        left = ring[i : i + m]
        right = ring[i + m : i + m + m][::-1]
        for p in range(2):
            x, a = groups(left, p)
            y, b = groups(right, 1 - p)
            if x:
                yield list(zip(x, y))
            for t in a.keys() & b.keys():
                yield list(zip(x[:t] + [a[t]] + x[t:], y[:t] + [b[t]] + y[t:]))


def selection(hs):
    # Balance by discarding surplus singletons before members of HH pairs.
    # When there are m pairs with m in {3,5} and a>m, break one pair instead.
    A, B = sorted(([i for i in hs if i % 2 == p] for p in [0, 1]), key=len)
    m = len(A)
    if len(B) == m:
        return sorted(hs)
    paired = [i for i in B if i - 1 in hs or i + 1 in hs]
    single = [i for i in B if i - 1 not in hs and i + 1 not in hs]
    if len(paired) == m and m in (3, 5):
        paired = paired[1:]
    return sorted(A + (paired + single)[:m])


def upper(word):
    h = word.count("H")
    if not h:
        return 0
    t = sum(x == y == "H" for x, y in zip(word, word[1:]))
    return min(
        ceiling(word),
        word[::2].count("H") * word[1::2].count("H") - t,
        2 * h - isqrt(4 * h - 1) - 1 - t,
    )


def dimers(word):
    hs = {i for i, c in enumerate(word) if c == "H"}
    assert all(i + 2 not in hs for i in hs)
    if "HH" not in word:
        return sparse(word)
    best = star(word)
    target = (3 * upper(word) + 7) // 8
    if score(word, best) >= target:
        return best
    seq = selection(hs)
    value, code, pairs = max((*arrange(p, hs), p) for p in options(seq))
    if value < target:
        value, code, pairs = optimize(hs)
    walk = realize(len(word), pairs, code)
    assert score(word, walk) >= value
    return max((walk, best), key=lambda v: score(word, v))
