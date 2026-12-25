"""Recheck request 79 and all circular X cuts on short binary words."""
from collections import Counter, defaultdict
from functools import partial
from random import Random

from audit_corners import interior
from audit_mass import by_parts, stats
from audit_twins import check, verify
from audit_whole_units import doubles, heads


def parts(E, F, a, b, x, y, W, q, l, r, B, M, **kwargs):
    # Sum the two outside bounds with a loss of at most one
    # original double and at most one uncovered Y site.
    if 3*x <= W and (2*a+x-1)//2 >= W+(b-y)+2:
        cap = 2*(W-1)-(b+y)-max(0, x-1)+1
        stats["improved caps"] += cap < M
        M = min(M, cap)
    return by_parts(E, F, a, b, x, y, W, q, l, r, B, M, reverse_gap=True, **kwargs)


def numerical():
    stats.clear()
    print(79, verify(79, 28, priority=True, demand=True,
                     check=partial(check, refine=interior, parts=parts)), dict(stats), flush=True)


def weight(x):
    return 2*len(x)-doubles(tuple(sorted(x)))


def inspect(x, y, stats):
    if not x:
        return
    bins = defaultdict(set)
    hd = heads(x)
    for z in y:
        if z-1 not in x and z+1 not in x:
            owner = sum(h < z for h in hd)-1
            bins[hd[owner]].add(z)
    k = len(y)-2*doubles(y)
    total = weight(x)
    for run in bins.values():
        stats["bins"] += 1
        p = min(run)
        rotated = sorted(x, key=lambda v: (v < p, v))
        sizes = [weight(rotated[:i]) for i in range(len(x)+1)]
        assert all(0 < b-a <= 2 for a, b in zip(sizes, sizes[1:]))
        if total < 3:
            continue
        n = next(i for i, a in enumerate(sizes) if 2*a >= total-1)
        assert n < len(x)
        for i, v in enumerate(rotated):
            stats["cuts"] += 1
            ring = sorted(x+y, key=lambda z: (z < v, z))
            first, last = min(ring.index(z) for z in run), max(ring.index(z) for z in run)
            left = tuple(sorted(rotated[:i]))
            right = tuple(sorted(rotated[i:]))
            assert set(left) == set(x).intersection(ring[last+1:])
            assert set(right) == set(x).intersection(ring[:first])
            loss = doubles(x)-doubles(left)-doubles(right)
            assert 0 <= loss <= 1
            if i != n:
                continue
            stats["chosen"] += 1
            stats["broken pair"] += loss
            stats["weight tight"] += 2*min(weight(left), weight(right)) == total-1
            front = tuple(sorted(set(y).intersection(ring[:last+1])))
            back = tuple(sorted(set(y).intersection(ring[first:])-{v-1}))
            assert len(front)+len(back) >= len(y)+len(run)-1
            scores = []
            for block, outside in ((left, front), (right, back)):
                assert all(abs(a-b)>1 for a in block for b in outside)
                assert len(outside)-2*doubles(outside) <= k+2
                assert 2*weight(block) >= total-2
                d, e = doubles(block), doubles(outside)
                m = min(len(block)-d, len(outside)-e)
                scores.append(m+min(d, m)+min(e, m))
            W = max(max(scores)+1, 3*doubles(x))
            if 2*(W+k)+5 <= total:
                assert len(run) <= 2*W-len(y)-doubles(x)
                stats["active caps"] += 1
                stats["active with loss"] += loss
                if total == 75 and k == 7 and W <= 28:
                    assert len(run) <= 14
                    stats["request 79"] += 1


def physical():
    stats = Counter()
    def test(n, mask):
        for sign in (-1, 1):
            x, y = [tuple(sorted(sign*i for i in range(p, n, 2) if mask >> i & 1))
                    for p in (0, 1)]
            inspect(x, y, stats)
            inspect(y, x, stats)
    for n in range(14):
        for mask in range(1 << n):
            test(n, mask)
    rng = Random(79)
    for _ in range(160):
        n = rng.randrange(60, 161)
        test(n, rng.getrandbits(n))
    # Exercise the tight weight threshold with the actual 39/39
    # populations, including sites on both sides of every double.
    for _ in range(60):
        start = [10*i for i in range(36)]
        x = sorted(start + [v+2 for v in rng.sample(start, 3)])
        chosen = rng.sample(start, 23)
        y = sorted([z for v in chosen[:16] for z in (v-1, v+1)] +
                   [v+1 for v in chosen[16:22]] + [365])
        for sign in (-1, 1):
            inspect(tuple(sorted(sign*i for i in x)), tuple(sorted(sign*i for i in y)), stats)
    assert stats["active with loss"] and stats["request 79"]
    print(dict(stats), flush=True)


if __name__ == "__main__":
    assert __debug__
    physical()
    numerical()
