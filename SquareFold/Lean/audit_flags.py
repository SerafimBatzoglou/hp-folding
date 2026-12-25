"""Cross-check exposure and credit using cyclic stack cancellation.

Use ordinary signed coordinates and the direct cluster and matrix counts
from audit_units. This test is independent of all Lean proof terms.
"""
from audit_units import groups, split, bound


def check(s, t):
    xs = {u[-1] for u in groups(s, 1)}
    ys = {u[-1] for u in groups(t, 1)}
    if len(xs) <= len(ys):
        return None
    row = sorted(xs | ys)
    # Cancel until no Y remains. Wrap to the preceding X if necessary.
    while any(z in ys for z in row):
        i = next(i for i, z in enumerate(row) if z in ys and row[i-1] in xs)
        row.pop(i)
        row.pop(i-1)
    actual = {z for z in row if z-1 in ys}
    exposed = {z for z in xs if z-1 in t and z+1 not in t}
    assert actual <= exposed, (s, t, actual, exposed)
    X, a, left, first, _ = split(s, t, 1)
    Y, b, right, _, _ = split(t, s, -1)
    edges = [(i, i-1) for i in s if i-1 in t]
    z = sum(i in left and j in right for i,j in edges)
    h = sum(i in first and j in right for i,j in edges)
    q = len(edges)
    credit = bound(q, X, Y, z, h, (a, b))
    n = len(exposed)
    assert n <= min(q-X[0]-X[1], q-Y[0]-Y[1])
    assert n <= 3 or n*(n-3) <= credit
    return len(actual), n


if __name__ == '__main__':
    assert __debug__
    total = strict = large = 0
    for mask in range(1 << 18):
        a, b = ({i for i in range(c,18,2) if mask >> i & 1} for c in (0,1))
        for x,y in ((a,b),(b,a)):
            for direction in (1,-1):
                result = check({direction*i for i in x}, {direction*i for i in y})
                if result is not None:
                    f,n = result
                    total += 1
                    strict += f < n
                    large += n >= 4
    for k in range(4, 101):
        # Each missing interleaved Y leaves the following X plain.
        s = set(range(0,8*k,4))
        t = set(range(3,8*k,8))
        assert check(s,t) == (k,k)
    print(total, 'positive rows,', strict, 'strict inclusions,', large,
          'with four or more exposures. Also checked 4 to 100 simultaneous flags.')
