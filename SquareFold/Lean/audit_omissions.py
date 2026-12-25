"""Compare the one-direction identity and omission bounds with raw HH edges.

Run in Lean/ with python3 audit_omissions.py. The kernel proof works for
arbitrary selections. This regression test uses all 16-site parity masks.
"""
from audit_units import split


def isolated(x, y):
    return {a for a in x if not {a - 1, a + 1} & y}


def check(x, y):
    centers = set()
    for i in sorted(x):
        if i - 2 not in centers:
            centers.add(i)
    e = isolated(x, y)
    f = isolated(y, x)
    edges = {(i, j) for i in x for j in y if abs(i - j) == 1}
    u = len(edges)
    p = sum(i in centers for i, _ in edges)
    busy = len(x - centers - e)
    assert p + len(f) <= len(y)
    fees = []
    for d in (1, -1):
        a, n, _, _, units = split(x, y, d)
        b, m, *_ = split(y, x, -d)
        assert units == len(centers)
        q = sum(i - j == d for i, j in edges)
        v = sum(i - j == d and i in centers for i, j in edges)
        assert b[3] + m + u + len(e) == q + len(x)
        assert a[3] + n + u + len(f) == q + len(y)
        fees.append(max(a[0], b[0]))
        assert fees[-1] <= q - v <= busy
    assert sum(fees) <= u - p <= 2 * busy
    omit = len(x - centers) - max(*fees, (u - len(y) + len(f) + 1) // 2)
    assert len(e - centers) <= omit
    assert max(len(e) - omit, len(centers) - len(y) + len(f)) <= len(e & centers)
    return u - p == 2 * busy and busy > 0


if __name__ == "__main__":
    assert __debug__
    tight = 0
    for mask in range(1 << 16):
        a, b = ({i for i in range(p, 16, 2) if mask >> i & 1} for p in (0, 1))
        tight += check(a, b) + check(b, a)
    assert tight > 0
    print(f"131072 ordered pairs passed in both directions, {tight} tight positive two-edge bounds")
