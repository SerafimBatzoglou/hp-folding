"""Reconstruct the generated permutation and every padded slot using Python integers."""
import sys

Q = 257
D = Q**8


def shift(x, a, b):
    # Evaluate the eight coordinates without using finite-field libraries.
    return sum(((x // Q**i + b * a**i) % Q)*Q**i for i in range(8))


def image(size, vertex, port):
    if size == 1:
        return 0
    base, label = divmod(vertex, D)
    for _ in (0, 1):
        port, start = divmod(port, Q**2)
        port, end = divmod(port, Q**2)
        label = shift(label, start % Q, start // Q)
        base = image(size // D, base, label)
        label = shift(label, end % Q, end // Q)
    return base*D + label


def test(n, i, p):
    size = 1
    while size < n:
        size *= D
    slot, c = divmod(p, D)
    x = slot*n + i
    if x >= size:
        return i, p, 0
    q, y = divmod(image(size, x, c), n)
    return y, q*D + c, 1


seen = set()
real = loops = moved = 0
images = {}
for line in sys.stdin:
    n, i, p, j, r = map(int, line.split())
    assert 0 <= i < n and 0 <= p < D*D
    assert 0 <= j < n and 0 <= r < D*D
    y, q, live = test(n, i, p)
    assert (j, r) == (y, q), (n, i, p, j, r, y, q)
    assert images.setdefault((n, j, r), (i, p)) == (i, p)
    real += live
    loops += 1-live
    moved += i != j
    seen.add(n)
assert seen == {1, 2, 19, 257, 65537, D-1, D, D+1, D*D-1, D*D, D*D+1, 2*D*D+53, D**3+17}
assert real+loops == 13*9*5*4 and min(real, loops, moved) > 0
print(f"{real} live, {loops} padded, {moved} changed vertices, {len(images)} distinct ports")
