"""Check the game format, ternary compilation, row order and recovery independently."""
import sys

stream = iter(sys.stdin)


def expect(*args):
    actual = next(stream).split()
    if list(map(str, args)) != actual:
        raise ValueError((args, actual))


def pair(x, y):
    return "".join("1" + bit for bit in x) + "0" + y


def table(entries):
    return pair("1" * len(entries), "".join(pair(t, "") for t in entries))


def edge(source, target, rel):
    return pair("1" * source, pair("1" * target, "1" * rel))


def clause(test, pattern, part):
    e, seed = divmod(test, 16384)
    p = seed % 4
    a, b, c = seed >> 10, (seed >> 6) & 15, (seed >> 2) & 15
    rel = (4, 9)[e]
    fst = (3 if p & 1 else 0) | (12 if p & 2 else 0)
    snd = p * 5
    queries = (a, b, a ^ b, c, c ^ (a & b), c ^ rel, c ^ fst, c ^ snd)
    inputs = [8 + 16 * e + z for z in queries] + [4 * (1 - e) + p, p]
    aux = 40 + 11 * (1024 * test + pattern)
    data = [(pattern >> i) & 1 for i in range(10)]
    x, y, z, r, f, g, h, i, m, n = data
    accepts = x ^ y == z and f ^ r == x * y and g != r and h ^ r == m and i ^ r == n
    if part < 2:
        force = int(part == 0 or accepts)
        addresses = [aux if force else aux + 10] * 3
        signs = [force] * 3
    else:
        k = part - 2
        addresses = [aux + k, inputs[k], aux + k + 1]
        signs = [0, 1 - data[k], 1]
    truth = "".join(str(int(any((t >> j) & 1 == s for j, s in enumerate(signs))))
                    for t in range(8))
    expect("T", (test * 1024 + pattern) * 12 + part, *addresses, truth)


expect("G", 32768 * 1024 * 12, 40 + 32768 * 1024 * 11,
       pair("11", table([edge(1, 0, 4), edge(0, 0, 9)])))
count = 0
for w in range(1024):
    for j in range(12):
        clause((7919 * w + 53) % 32768, w, j)
        count += 1
for t in (0, 16383, 16384, 32767):
    for w in (0, 1, 3, 21, 218, 553, 1023):
        for j in range(12):
            clause(t, w, j)
            count += 1

for mask in range(256):
    labels = []
    for part in (mask % 16, mask // 16):
        labels.append("1" if (part ^ 12).bit_count() < (part ^ 10).bit_count() else "")
    for suffix in ("false", "true"):
        expect("D", mask, suffix, table(labels))
if next(stream, None) is not None:
    raise ValueError("extra records")
print(f"{count} sampled ternary rows, {3*count} addresses, {8*count} truth bits, 512 decoded label tables")
