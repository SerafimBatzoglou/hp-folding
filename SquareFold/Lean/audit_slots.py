"""Independent enumeration for request 116 and physical checks for four intervals.

Use exact edge totals and explicit interior matrix assignments. If any
assignment might pass, re-pack each side separately at the chosen g.
Check the interval bounds by enumerating the sizes of the four groups.
"""
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import lru_cache
from random import Random
from audit_mass import fixed, stats
from audit_swing_runs import best, pair_limit
from audit_twins import check, classes, excess, verify
from audit_whole_units import heads


@lru_cache(None)
def capacity(y, t, population=58):
    """Total outside t using the actual four intervals of the proof."""
    assert y >= 21 and t <= 20
    i, j = (5, 13) if y >= 28 else (7, 14)
    sizes = []
    for start, stop in [(0, i), (i, j), (j, 21), (21, y+1)]:
        # For an empty interval there is no left/right requirement.
        limit = max([0] + [s for s in range(1, population+1)
                           if best(t, s, start, y+1-stop) <= 20])
        sizes.append(limit)
    if y >= 28 and t >= 16:
        assert sizes[1] <= 4 and sizes[2] <= 7 and sum(sizes)+2*t <= 51
    elif y == 27 and t >= 14:
        assert sizes[1] <= 6 and sizes[2] <= 6 and sum(sizes)+2*t <= 52
    return sum(sizes)


@lru_cache(None)
def reprice(a, b, x, y, E, F, l, r, q, g, B, M):
    assert y >= 21 and min(E, F) >= 1 and E <= 58
    d = x-max(g, (q-l+1)//2)
    if d < 0:
        return -1
    h = max(i for i in range(41) if i + min(y, i-(x-(q-l+1)//2)) < 41)
    c, k = M, b-y
    if 3*x <= 41 and (2*(a//2) >= 43+k or 2*a+x >= 2*(44+k)):
        c = min(c, 81-b-y-x)
    # Check all possible terminal sizes at the worst omission count.
    sizes = [t for t in range(21) if t+capacity(y, t) >= E-d]
    if not sizes or not min(h, d+max(sizes)):
        return -1
    h = min(h, d+max(sizes))
    limit = -1
    for p in range((E+h-1)//h, E+1):
        if p == 2 and E-d > pair_limit(41, y):
            continue
        for u in range((F+c-1)//c, min(F, p+l+r)+1):
            if p > u+b-(F+1)//2:
                continue
            stats['repacked part counts'] += 1
            z = fixed(E, F, h, c, p, u)
            if 2*(z+p*u) + max(0, a+b-(a-x)*k) <= B:
                limit = max(limit, 8*(B-2*z+p*u))
    return limit


def examine(N, L, W, a, b, D, q, I, first, edges, M, bill):
    def refine(q, x, y, l, r, f, n, m, singles, right, ceiling):
        A, B = l-n, r-m
        E, F = N+q-r-edges, L+q-l-edges
        assert l-singles <= x-q+f+l
        for g in range(m, min(x, y, q-l, (q-B)//2)+1):
            left = excess(l-singles, max(0, y-q+g))
            for c in range(min(q-2*f-A, r)+1):
                for d in range(min(q-2*g-B, l)+1):
                    i, j = q-2*f-A-c, q-2*g-B-d
                    prod = (q-f)*(q-g)+f*g-c*j-d*i
                    second = A*(q-g-j)+(f+c)*B+n*d+c*m
                    cost = prod+second-3*q+2*f+2*g+i+j+max(i, j)-min(f-n, g-m)
                    value = 8*(cost+left+right)
                    stats["short assignments"] += 1
                    if value <= ceiling:
                        stats["needs slots"] += 1
                        top = reprice(a, b, x, y, E, F, l, r, q, g, bill, M)
                        assert value > top, (N, L, a, b, q, edges, l, r, f, g, n, m,
                                             singles, c, d, value, top)
    check(N, L, W, a, b, D, q, I, first, edges, M, bill, refine=refine)


def numerical():
    stats.clear()
    print(116, verify(116, 41, priority=True, demand=True, check=examine),
          dict(stats), reprice.cache_info(), flush=True)


def reading(A, B, sign, n, out):
    if not A or not B:
        return
    assert all(0 <= z < n for z in A+B)
    # Construct centers in original order, then change reading.
    centers = set()
    for z in A:
        if z-2 not in centers:
            centers.add(z)
    X, Y = [tuple(sorted(sign*z for z in S)) for S in (A, B)]
    xs, ys = set(X), set(Y)
    e = [z for z in X if z-1 not in ys and z+1 not in ys]
    f = [z for z in Y if z-1 not in xs and z+1 not in xs]
    live = [z for z in e if sign*z in centers]
    labels = sorted(-z for z in heads(tuple(-z for z in reversed(Y))))
    hx = heads(X)
    mids = [z+1 for z in Y if z not in labels]
    owner = {z: labels[bisect_right(labels, z) % len(labels)] for z in e}
    p = len(set(owner.values()))
    u = len({hx[bisect_left(hx, z)-1] for z in f})
    assert p <= u+len(labels)-(len(f)+1)//2
    out['readings'] += 1
    out['tight gaps'] += p > 0 and p == u+len(labels)-(len(f)+1)//2
    marked = {z for z in X if z-1 in ys}
    t = {1-z for z in Y}
    F, _, _, _, l, long, _, x, _ = classes(xs, marked)
    g = classes(t, {-z for z in marked})[0]
    assert long <= x-len(marked)+F+l
    assert len(e)-len(live) <= x-max(g, (len(marked)-l+1)//2)
    assert len(centers)+x == len(X)
    for h in set(owner.values()):
        # Rotate by slicing the circle at h-1.
        ring = sorted(live + mids)
        index = bisect_left(ring, h-1)
        ring = ring[index:] + ring[:index]
        k = 0
        slots = [[] for _ in range(len(mids)+1)]
        for z in ring:
            if z in mids:
                k += 1
            else:
                slots[k].append(z)
        assert k == len(mids) and sum(map(len, slots)) == len(live)
        assert all(z in slots[-1] for z in live if owner[z] == h)
        out['cuts'] += 1
        if k < 21:
            continue
        out['large cuts'] += 1
        out['27 or more'] += k >= 27
        tail = len(slots[-1])
        if tail > 20:
            continue
        i, j = (5, 13) if k >= 28 else (7, 14)
        slots[-1] = []
        for a, b in [(0, i), (i, j), (j, 21), (21, k+1)]:
            block = [z for group in slots[a:b] for z in group]
            if not block:
                continue
            before = sum(z in mids for z in ring[:ring.index(block[0])])
            after = sum(z in mids for z in ring[ring.index(block[-1])+1:])
            assert before >= a and after >= k+1-b
            if best(tail, len(block), before, after) >= 21:
                break
        else:
            assert len(live)-tail <= capacity(k, tail, max(58, len(live)))
            out['capacity checks'] += 1


def physical():
    out = Counter()
    def test(n, mask):
        a, b = [tuple(i for i in range(color, n, 2) if mask >> i & 1) for color in range(2)]
        for sign in (-1, 1):
            reading(a, b, sign, n, out)
            reading(b, a, sign, n, out)
    for n in range(14):
        for mask in range(1 << n):
            test(n, mask)
    rng = Random(116)
    for _ in range(1600):
        n = rng.randrange(180, 361)
        test(n, sum(1 << z for z in range(n) if rng.randrange(10) < (8 if z % 2 else 6)))
    # Force nonempty, long terminal groups beside 27 or 28 midpoints.
    for y in (27, 28, 29):
        for t in range(13, 22):
            for s in range(1, 21):
                mask = sum(1 << (4*i+1) for i in range(t))
                mid = 4*t+6
                mask += sum(1 << (mid+2*i) for i in range(26))
                end = mid+56+4*s
                mask += sum(1 << (mid+55+4*i) for i in range(s))
                mask += sum(1 << (end+2*i) for i in range(2*y-26))
                test(end+4*y, mask)
    print(dict(out), flush=True)


if __name__ == "__main__":
    assert __debug__
    physical()
    numerical()
