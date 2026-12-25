"""Adversarial geometric checks for the skipped-unit cap.

Use explicit coordinate lists, a maximum matching recurrence and both
orientations. No Lean-generated data or closure tables enter these tests.
"""
from collections import Counter, defaultdict
from random import Random

from audit_whole_units import doubles, heads


def rotate(values, v):
    return sorted(values, key=lambda z: (z < v, z))


def inspect(x, y, stats):
    h = heads(x)
    if len(h) < 3:
        return
    tail = set(x)-set(h)
    full = {v for v in h if v+2 in tail and v-1 in y and v+1 in y}
    q = sum(v-1 in y for v in x)
    l = sum(v-1 in y and v-2 not in x for v in x)
    d = doubles(x)
    assert len(tail) == d and d-len(full) <= 2*d-q+l
    k = len(y)-2*doubles(y)
    bins = defaultdict(set)
    for z in y:
        if z-1 not in x and z+1 not in x:
            bins[h[sum(v < z for v in h)-1]].add(z)
    for u, run in bins.items():
        stats["bins"] += 1
        a = rotate(h, u+1)
        block = [(v, v+2) if v+2 in tail else (v,) for v in a]
        eligible = []
        for i in range(1, len(a)-1):
            v, w = a[i:i+2]
            if len(block[i]) == 2 and v not in full:
                continue
            eligible.append(i)
            stats["cuts"] += 1
            first, last = rotate(run, v)[0], rotate(run, v)[-1]
            front = rotate(y, v)
            back = rotate(y, w)
            front = tuple(sorted(front[:front.index(last)+1]))
            back = tuple(sorted(set(back[back.index(first):])-{w-1}))
            assert set(front).union(back) == set(y)
            overlap = set(front).intersection(back)
            assert run <= overlap
            if v in full:
                assert v+1 in overlap-run
                stats["full skips"] += 1
            left = tuple(sorted(sum(block[:i], ())))
            right = tuple(sorted(sum(block[i+1:], ())))
            assert doubles(left)+doubles(right) >= d-(v in full)
            scores = []
            for X, Y in ((left, front), (right, back)):
                assert all(z+1 not in X and z-1 not in X for z in Y)
                p, r = doubles(X), doubles(Y)
                assert len(Y)-2*r <= k+2
                m = min(len(X)-p, len(Y)-r)
                scores.append(m+min(p, m)+min(r, m))
            W = max(max(scores)+1, 3*d)
            if 2*min(i, len(a)-1-i) >= W+k+2:
                assert len(y)+len(run)+d <= 2*(W-1)
                stats["active"] += 1
                stats["active full skips"] += v in full
                stats["at 34"] += W <= 34 and 2*min(i, len(a)-1-i) >= 36+k
        for n in range(1, len(a)//2+1):
            if 2*n+2*d-q+l < len(a):
                assert any(n <= i < len(a)-n for i in eligible)
                stats["pigeonhole"] += 1


def physical():
    stats = Counter()
    for n in range(14):
        for mask in range(1 << n):
            for sign in (-1, 1):
                x, y = [tuple(sorted(sign*i for i in range(p, n, 2) if mask >> i & 1))
                        for p in (0, 1)]
                inspect(x, y, stats)
                inspect(y, x, stats)
    rng = Random(96)
    for _ in range(60):
        n = rng.randrange(60, 121)
        mask = rng.getrandbits(n)
        x, y = [tuple(i for i in range(p, n, 2) if mask >> i & 1) for p in (0, 1)]
        inspect(x, y, stats)
    for _ in range(30):
        starts = [10*i for i in range(42)]
        chosen = rng.sample(starts, 6)
        x = tuple(sorted(starts + [v+2 for v in chosen]))
        y = tuple(sorted([z for v in chosen for z in (v-1, v+1)] + [425]))
        inspect(x, y, stats)
        inspect(tuple(-v for v in reversed(x)), tuple(-v for v in reversed(y)), stats)
    assert stats["active full skips"] and stats["at 34"] and stats["pigeonhole"]
    print(dict(stats), flush=True)


if __name__ == "__main__":
    assert __debug__
    physical()
