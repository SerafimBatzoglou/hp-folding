"""Independent checks of the two-run restriction and its use at 119."""
from bisect import bisect_right
from functools import lru_cache, partial

from audit_mass import by_parts, stats
from audit_paired import check
from audit_run_budget import verify
from audit_whole_units import doubles, heads


def best(r, s, u, v):
    return max(min(r + s, u), min(r + s, v), min(r, u + v), min(s, u + v),
               min(r, u) + min(s, v), min(r, v) + min(s, u))


@lru_cache(None)
def pair_limit(W, y):
    assert 2 * y >= W
    return max(r + s for r in range((W + 1) // 2) for s in range((W + 1) // 2)
               if any(2 * best(r, s, u, y - u) < W for u in range(y + 1)))


def numerical():
    stats.clear()
    direct = partial(by_parts, pair_limit=pair_limit)
    print(119, verify(119, 42, priority=True, demand=True,
                      check=partial(check, mass=direct)), dict(stats), flush=True)


@lru_cache(None)
def chain(s):
    if len(s) <= 1:
        return 0
    return max(chain(s[1:]), chain(s[:-1]), (s[0] != s[-1]) + chain(s[1:-1]))


def nested(s):
    return max((chain(s[j:] + s[:j]) for j in range(len(s))), default=0)


def formula(h, y):
    return max(h, 2 * h - (y + 1) // 2, 2 * (2 * h - y))


def physical(x, y, sign, n):
    if not x or not y:
        return
    # The fixed centers start at the left in the original word.
    # Find them without using the reverse pairing.
    ctr = set()
    for z in x:
        if z - 2 not in ctr:
            ctr.add(z)
    assert len(ctr) == len(x) - doubles(x)
    iso = [z for z in x if z - 1 not in y and z + 1 not in y]
    xs = sorted(sign * z for z in iso if z in ctr)
    ys = sorted(sign * z for z in y)
    labels = sorted(-z for z in heads(tuple(-z for z in reversed(ys))))
    owners = {labels[bisect_right(labels, sign*z) % len(labels)] for z in iso}
    if len(owners) != 2:
        return
    stats["two-bin readings"] += 1
    mids = [z + 1 for z in ys if z not in labels]
    assert len(mids) == doubles(y)
    assert all(z - 1 in ys and z + 1 in labels for z in mids)
    assert len(iso) <= len(xs) + doubles(x)
    # Try the cyclic order directly. The dynamic program can skip
    # either endpoint and has no information about the four blocks.
    period = n + 4 + n % 2
    circle = sorted([(z, 1) for z in xs] + [(z, 0) for z in mids])
    for j, (z, _) in enumerate(circle):
        diff = (circle[(j+1) % len(circle)][0] - z) % period
        if len(circle) > 1:
            assert diff >= 4 and diff % 2 == 0
    order = tuple(t for z, t in circle)
    score = nested(order)
    u, v = sorted(owners)
    roll = [(z + period * (z < u-1), t) for z, t in circle]
    a = sorted((z, t) for z, t in roll if z < v-1)
    b = sorted((z, t) for z, t in roll if z >= v-1)
    for group in (a, b):
        types = [t for z, t in group]
        assert types == sorted(types)
    r, s = [sum(t for z, t in group) for group in (a, b)]
    k, l = len(a) - r, len(b) - s
    stats["both mixed orders possible"] += min(r, s, k, l) > 0
    assert best(r, s, k, l) <= score
    if score < len(mids):
        assert len(xs) <= formula(score, len(mids))
        stats["nontrivial cap"] += 1
    stats["improves single attempts"] += score > max(
        min(r + s, k), min(r + s, l), min(r, k+l), min(s, k+l))


def exhaustive():
    for n in range(17):
        for mask in range(1 << n):
            stats["words"] += 1
            a, b = [tuple(i for i in range(color, n, 2) if mask >> i & 1) for color in range(2)]
            for sign in (-1, 1):
                physical(a, b, sign, n)
                physical(b, a, sign, n)
    print(dict(stats), flush=True)
    # Compare with direct optimization over integer block sizes.
    for h in range(26):
        for y in range(h+1, 37):
            assert pair_limit(2*h+1, y) <= formula(h, y)
    print("direct bounds", pair_limit.cache_info().currsize, flush=True)


if __name__ == "__main__":
    assert __debug__
    exhaustive()
    numerical()
