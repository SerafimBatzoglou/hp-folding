"""Adversarial check of the whole-unit cut using actual HP words.

Use literal rotated site lists and a maximum-matching recurrence.
Check all live bins and every possible split, including empty halves.
"""
from collections import Counter, defaultdict
from functools import lru_cache


@lru_cache(None)
def doubles(xs):
    if len(xs) < 2:
        return 0
    skip = doubles(xs[1:])
    if xs[0] + 2 == xs[1]:
        return max(skip, 1 + doubles(xs[2:]))
    return skip


def heads(xs):
    # Pick pairs from the right end. Only the X order needs fixing.
    result = []
    end = len(xs)
    while end:
        end -= 1
        if end and xs[end - 1] + 2 == xs[end]:
            end -= 1
        result.append(xs[end])
    return list(reversed(result))


def check(x, y, counts):
    if not x:
        return
    start = heads(x)
    assert len(start) == len(x) - doubles(x)
    bins = defaultdict(list)
    for z in y:
        if z - 1 not in x and z + 1 not in x:
            owner = sum(h < z for h in start) - 1
            bins[owner % len(start)].append(z)
    singles = len(y) - 2 * doubles(y)
    for owner, run in bins.items():
        counts["bins"] += 1
        counts["crosses ends"] += min(run) < x[0] and max(run) > x[-1]
        for n in range(len(start)):
            v = start[(owner + 1 + n) % len(start)]
            order = sorted(x + y)
            i = order.index(v)
            walk = order[i:] + order[:i]
            p, q = min(walk.index(z) for z in run), max(walk.index(z) for z in run)
            assert not set(x).intersection(walk[p:q + 1])
            early = tuple(sorted(set(x).intersection(walk[:p])))
            late = tuple(sorted(set(x).intersection(walk[q + 1:])))
            front = tuple(sorted(set(y).intersection(walk[:q + 1])))
            back = tuple(sorted(set(y).intersection(walk[p:]) - {v - 1}))
            assert len(late) - doubles(late) == n
            assert doubles(early) + doubles(late) == doubles(x)
            assert set(front) & set(back) >= set(run)
            assert set(y) - set(front) - set(back) <= {v - 1}
            assert len(front) + len(back) >= len(y) + len(run) - 1
            counts["one-site bound tight"] += len(front) + len(back) == len(y) + len(run) - 1
            counts["cuts"] += 1
            for block, outside in [(early, back), (late, front)]:
                assert all(abs(a - b) > 1 for a in block for b in outside)
                extra = len(outside) - 2 * doubles(outside) - singles
                assert extra <= 2
                counts["two extra singles"] += extra == 2


if __name__ == "__main__":
    assert __debug__
    counts = Counter()
    for length in range(15):
        for bits in range(1 << length):
            counts["words"] += 1
            h = tuple(i for i in range(length) if bits >> i & 1)
            for sign in [-1, 1]:
                for parity in [0, 1]:
                    x, y = [tuple(sorted(sign * i for i in h if i % 2 == b))
                            for b in (parity, 1 - parity)]
                    check(x, y, counts)
    print(dict(counts))
