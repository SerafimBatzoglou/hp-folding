"""Adversarial checks for the two long-mark populations at requests 85 and 122."""
from collections import Counter
from itertools import product
from random import Random
from audit_run_budget import verify
from audit_mass import by_parts, stats
from audit_swing_runs import pair_limit
from audit_whole_units import heads


def excess(i, j):
    return max(0, i*j-i-j)


def check(N, L, W, a, b, D, q, I, first, edges, M, bill, *, refine=None, parts=by_parts):
    assert a > b
    x, y = N-a, L-b
    for r in range(first, q-I+1):
        for l in range(q-I+1):
            if max(l, r) != q-I or 4*(edges-q+l) < D:
                continue
            E, F = N+q-r-edges, L+q-l-edges
            if min(E, F) < 0:
                # These are exact counts from the edge total, so impossible.
                stats['negative isolation'] += 1
                continue
            top = parts(E, F, a, b, x, y, W, q, l, r, bill, M,
                           pair_limit=pair_limit, small_marks=True)
            if top == -1 or top < 4*q*(q-3):
                continue
            # Scan long doublets n and m on the two arms independently,
            # then assign free and marked doubles. No substitution of
            # minimum A and B or minimization of a function of f,u.
            stats['needs matrix'] += 1
            assert q >= 7 or refine, (N, L, a, b, q, l, r, top)
            for n in range(min(l, I)+1):
                A = l-n
                for m in range(min(r, I)+1):
                    B = r-m
                    d = 4*q-l-(8 if l <= r else 12)
                    e = 4*q-r-(12 if l <= r else 8)
                    # As in audit_paired, retain the exact imbalance loss.
                    price = 4*q*(q-1)-8*I+(d+l)*A+(e+r)*B-(A-B)**2
                    if price > top:
                        continue
                    for f in range(n, min(q-r, x, (q-A)//2)+1):
                        # Use the most fully marked Y doubles possible.
                        g = min(q-l, y, (q-B)//2)
                        if g < m:
                            continue
                        remaining = max(q-A-2*f if r >= 2 else 0, q-B-2*g if l >= 2 else 0)
                        if price+8*remaining > top:
                            continue
                        for singles in range(max(0, l-x), min(A, a-x)+1):
                            used = q-f-singles
                            if not 0 <= used <= x:
                                continue
                            stats['assignments'] += 1
                            left = excess(l-singles, max(0, y-q+m))
                            right = excess(x-used, max(m, r-(b-y)))
                            value = price+8*(remaining+left+right)
                            if refine and value <= top:
                                refine(q, x, y, l, r, f, n, m, singles, right, top)
                                continue
                            assert value > top, (N, L, W, a, b, q, l, r, edges,
                                                 n, m, f, singles, value, top)


def numerical():
    for c, w in [(85, 30), (122, 43)]:
        stats.clear()
        print(c, verify(c, w, priority=True, demand=True, check=check),
              dict(stats), flush=True)


def classes(s, marks):
    hd = set(heads(sorted(s)))
    double = {z-2 for z in s-hd}
    full = {z for z in double if {z, z+2} <= marks}
    first = hd & marks - full
    A = sum(z-2 not in s for z in first)
    c = len(first)-A
    second = marks-hd
    i = len(second)-len(full)
    l = sum(z-2 not in s for z in marks)
    u = sum(z in marks and z-2 not in s for z in double)
    free = sum(not {z, z+2} & marks for z in double)
    return len(full), c, i, A, l, u, free, len(double), second


def physical(s, t, count):
    count['arm pairs'] += 1
    marks = s & {-z for z in t}
    q = len(marks)
    f, c, i, A, l, u, U, x, sx = classes(s, marks)
    g, d, j, B, r, v, V, y, sy = classes(t, {-z for z in marks})
    assert f <= q-r and g <= q-l
    assert f <= y and g <= x
    count['opposite binding'] += int((g and g == q-l) or (f and f == q-r))
    if min(l, r) < 2:
        return
    count['both at least two'] += 1
    z = len(sx & {-w for w in sy})
    n, m = l-A, r-B
    # Direct lower term from the two physical products.
    prod = (q-f)*(q-g)+f*g-c*j-d*i
    extra = A*(q-g-j)+(f+c)*B+n*d+c*m
    single = max(0, i-z)+max(0, j-z)
    G = prod+extra-3*q+2*f+2*g+i+j+z+single-min(f-n, g-m)
    d0, e0 = 4*q-l-12+4*(l <= r), 4*q-r-12+4*(l > r)
    base = 4*q*(q-1)-8*(q-max(l, r))
    assert base+d0*A+e0*B+8*max(q-2*f-A, q-2*g-B) <= 8*G
    if q < 7:
        return
    count['new price'] += 1
    k = len(t)-2*y
    a = max(0, l-u, l-f, l+max(l, r)-q)
    b = max(0, r+max(l, r)-q)
    assert a <= A and b <= B
    core = base+d0*a+e0*b+8*max(0, q-2*f-a, 2*l-q-b)
    if q >= 10:
        core += l*a+r*b-(a-b)**2
        count['exact loss'] += 1
    left = excess(u, max(0, y-q))
    right = excess(max(0, x-q+f+l-u), max(0, r-k))
    assert core <= 8*G and left <= excess(u, V) and right <= excess(U, v)


def audit():
    count = Counter()
    sets = [{2*i for i in range(8) if mask >> i & 1} for mask in range(256)]
    for x, y in product(sets, repeat=2):
        physical(x, {-z for z in y}, count)
    rng = Random(122)
    for _ in range(20000):
        width = rng.randrange(12, 81)
        a, b = rng.randrange(3, 11), rng.randrange(3, 11)
        physical({2*i for i in range(width) if rng.randrange(10) < a},
                 {-2*i for i in range(width) if rng.randrange(10) < b}, count)
    print(dict(count), flush=True)


if __name__ == "__main__":
    assert __debug__
    audit()
    numerical()
