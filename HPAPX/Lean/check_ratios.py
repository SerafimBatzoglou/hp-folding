"""Check the Lean ratio output by the line equation at neighboring knots."""
from fractions import Fraction as F
import sys


def check_line(A, x, y):
    assert x > 1 and y > 1
    # Locate by the target ordinate alone, scanning upward.
    s = 1 / (y - 1)
    n = 0
    while (7 * (n + 1)) // 2 <= s:
        n += 1
    lo, hi = 7*n//2, 7*(n+1)//2
    assert lo <= s < hi
    assert (s - lo) * (x - 1) == (A - n * (x - 1)) * (hi - lo)
    return n


expected = {(A, a, b) for A in (1, 2, 5, 17)
            for a in range(1, 13) for b in range(1, 13)}
values = {}
boundaries = initial = 0
for line in sys.stdin:
    A, a, b, v, yn, yd, zn, zd = map(int, line.split())
    expected.remove((A, a, b))
    x, y, z = 1 + F(a, b), F(yn, yd), F(zn, zd)
    n = check_line(A, x, y)
    check_line(A, z, x)
    assert v == n + 1 and 1 + F(1, v) <= x
    if n == 0:
        assert x > A
        initial += 1
    else:
        assert y <= 1 + F(1, 7*n//2)
        boundaries += (x - 1)*n == A
    by_x = values.setdefault(A, {})
    assert by_x.setdefault(x, (y, z)) == (y, z)
assert not expected
assert boundaries > 0 and initial > 0
for by_x in values.values():
    pairs = [by_x[x] for x in sorted(by_x)]
    for (y, z), (yy, zz) in zip(pairs, pairs[1:]):
        assert y < yy and z < zz
print(f"576 forward and 576 inverse checks, {boundaries} knots, {initial} initial cases")
