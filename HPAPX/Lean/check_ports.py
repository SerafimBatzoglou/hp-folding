"""Reconstruct small complete permutation tables, the real prime-field moves, and routed predicates."""
import sys

stream = iter(sys.stdin)


def expect(*args):
    actual = next(stream).split()
    if list(map(str, args)) != actual:
        raise ValueError((args, actual))


def small(level, x, port):
    if level == 0:
        return 0
    base, label = divmod(x, 16)
    for i in range(4):
        if port & (8 >> i):
            label = {0: 7, 7: 0}.get(label, label)
        else:
            label = (label + 1) % 16
        if i % 2 == 0:
            base = small(level - 1, base, label)
    return 16 * base + label


def digits(x):
    return [(x // 257**i) % 257 for i in range(8)]


D = 257**8


def image(size, x, port, inverse=False):
    if size == 1:
        return 0
    base, label = divmod(x, D)
    vector = digits(label)
    key = digits(port)
    moves = list(zip(key[::2], key[1::2]))
    if inverse:
        moves.reverse()
    for i, (a, b) in enumerate(moves):
        vector = [(c + (-b if inverse else b) * a**j) % 257 for j, c in enumerate(vector)]
        label = sum(z * 257**j for j, z in enumerate(vector))
        if i % 2 == 0:
            base = image(size // D, base, label, inverse)
    return D * base + label


def owner(i, j):
    return (i * i + 3 * j * j + j + 1) % 5


groups = [[(i, j) for i in range(7) for j in range(3) if owner(i, j) == w]
          for w in range(6)]


def route(i, j, port):
    if i >= 7:
        return i, j, port
    group = groups[owner(i, j)]
    slot, key = divmod(port, D)
    index = slot * len(group) + group.index((i, j))
    size = 1 if len(group) == 1 else D
    if index >= size:
        return i, j, port
    block, rank = divmod(image(size, index, key), len(group))
    u, k = group[rank]
    return u, k, block * D + key


def accepts(i, j, k, x, y):
    if i >= 7:
        return True
    val = sum((z + 1) * ((x >> z) & 1) for z in range(3))
    return (i + val) % 3 == 1 and ((x >> j) & 1) == ((y >> k) & 1)


tables = ranks = moved = sockets = inverse_cases = 0
for level in range(3):
    for i in range(16**level):
        for port in range(16):
            expect("S", level, small(level, i, port))
            tables += 1
for i in range(7):
    for j in range(3):
        v = owner(i, j)
        r = groups[v].index((i, j))
        expect("R", i, j, v, r, r)
        ranks += 1
for i in (*range(8), D - 1):
    for j in range(3):
        for p in (0, 1, 257, 1303595175207124, D - 1, D, D + 257, 2 * D - 1, D * D - 1):
            u, k, q = route(i, j, p)
            truth = "".join(str(int(accepts(i, j, k, x, y))) for x in range(8) for y in range(8))
            expect("M", i, j, p, u, "true", "false", k, q, 0, 1, truth)
            moved += int((i, j) != (u, k))
            sockets += 1
for level in range(4):
    size = D**level
    for i in (0, size // 2, size - 1):
        for p in (0, 1, 257, D - 1, 712364725631234):
            u, v = image(size, i, p), image(size, i, p, True)
            assert image(size, u, p, True) == image(size, v, p) == i
            expect("I", size, i, p, u, v)
            inverse_cases += 1
if next(stream, None) is not None:
    raise ValueError("extra records")
print(f"{tables} small table entries, {ranks} ranks, {sockets} fixed sockets ({moved} changed), "
      f"{sockets*64} predicate bits, {inverse_cases} forward/inverse pairs")
