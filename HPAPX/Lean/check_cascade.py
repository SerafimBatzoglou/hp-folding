"""Independently check endpoint order, dimension thresholds and the packet tree traversal."""
from itertools import product
import sys


def require(ok, field):
    if not ok:
        raise ValueError(field)


def low(v, w):
    return format(v % (1 << w), f"0{w}b")[::-1]


def check(lines):
    stream = iter(lines)
    sizes = roots = repeated = absent = leaves = digits = 0
    threshold = (1 << 256)//6
    cases = list(product((2, 3, 4, 8, 16, 4096), (0, 1, 2, 3, 7, 63, 64, 65, 12345)))
    cases.extend((2, g) for g in (threshold-1, threshold, threshold+1, threshold+2, 1 << 257, 1 << 512))
    for r, g in cases:
        b = max(1, (6*g).bit_length())
        h = 1
        while r**(4*(2**h)) < b:
            h += 1
        scale = r**(2**h)
        num = 1 << sum(2*r**(2**i) for i in range(h))
        fields = next(stream).split()
        require(fields == ["H", *map(str, (r, g, h, scale, scale**4, num))], "dimensions")
        sizes += 1

    for g in (0, 1, 2, 3, 5, 8, 13):
        vertices = []
        for j in range(g):
            vertices += [(0, j % 2), (2, j), (0, j), (1, j % 3), (1, j), (2, 2*j+1)]
        first = {}
        for q, v in enumerate(vertices):
            first.setdefault(v, q)
        for q, key in enumerate(vertices+[(i, 128) for i in range(3)]):
            p = first.get(key, 6*g)
            row = ["V", str(g), str(key[0]+3*key[1]), str(p), low(p, 256)]
            require(next(stream).split() == row, "vertex number or root bits")
            roots += 1
            repeated += p < q < 6*g
            absent += key not in first

    def visit(r, h, n, j, parent, path):
        nonlocal leaves, digits
        row = next(stream).split()
        require(row[:6] == ["L", *map(str, (r, h, n, j, parent))], "source block")
        require(row[6] == ",".join(map(str, path)), "port order")
        # Pack each symbol as a Python integer. Take alternating parent bits and XOR with port.
        value = (7+13*parent) % (1 << min(8, r**(4*(2**h))))
        for i, port in zip(reversed(range(h)), path, strict=True):
            width = r**(4*(2**i))
            sampled = sum(((value >> (2*t+port % 2)) & 1) << t
                          for t in range(min(width, value.bit_length())))
            value = (sampled ^ port) % (1 << width)
        expect = low(value, r**4)
        require(row[7:] == [expect, expect], "cascade or computed path")
        leaves += 1
        digits += h

    for r, h, n in ((1, 4, 3), (2, 1, 2), (2, 2, 2), (3, 1, 3)):
        # Enumerate in tree order without division or remainder on the global rank.
        radices = [1 << (2*r**(2**i)) for i in reversed(range(h))]
        for j, (p, *path) in enumerate(product(range(n), *map(range, radices))):
            visit(r, h, n, j, p, path)
    for j in (0, 1, 15, 16, 17, 4095, 4096, 4097, 2**43-1, 2**43, 2**44, 2**45, 3*2**44-1):
        visit(2, 3, 3, j, j >> 44, ((j >> 12) & (2**32-1), (j >> 4) & 255, j & 15))
    require(next(stream, None) is None, "extra input")
    return (f"{sizes} dimensions, {roots} roots ({repeated} repeated, {absent} absent), "
            f"{leaves} leaves, {digits} child digits")


if __name__ == "__main__":
    lines = list(sys.stdin)
    print(check(lines))
    for op, column in (("H", 3), ("H", 6), ("V", 3), ("V", 4), ("L", 5),
                       ("L", 6), ("L", 7), ("L", 8)):
        altered = lines.copy()
        i = next(i for i, s in enumerate(altered) if s.startswith(op+" "))
        row = altered[i].split()
        v = row[column]
        row[column] = ("0" if v[0] == "1" else "1")+v[1:]
        altered[i] = " ".join(row)
        try:
            check(altered)
        except ValueError:
            continue
        raise ValueError(("missed corruption", op, column))
    print("8 deliberate corruptions detected")
