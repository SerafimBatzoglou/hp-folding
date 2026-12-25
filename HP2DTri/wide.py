"""Read and verify short exceptional paths for the five-eighths certificate."""

from functools import cache
from pathlib import Path
from checks import adjacent, audit
from rows import ends
from strip_check import text
from ports import upper

D = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))


def vertical(p, k):
    x, y = p
    return x, y + (k if y > 0 else -k)


def turn(a, b):
    assert a[0] == b[0] and a[1] * b[1] > 0
    y = max((a[1], b[1]), key=abs)
    return a[0] + (1 if y > 0 else -1), y


def route(a, b, n):
    if n == 2:
        return [a, b]
    if a[0] == b[0]:
        c = turn(a, b)
        if abs(a[1]) < abs(b[1]):
            return [a] + route(c, b, n - 1)
        return route(a, c, n - 1) + [b]
    k = (n + int(adjacent(vertical(a, 1), b))) // 2
    return [vertical(a, j) for j in range(k)] + [
        vertical(b, j) for j in reversed(range(n - k))
    ]


def parse(flags, steps):
    cells = [(0, 0)]
    for c in steps:
        dx, dy = D[int(c)]
        x, y = cells[-1]
        cells.append((x + dx, y + dy))
    g = tuple("0SL".index(x) for x in flags)
    v = audit(text(g), cells)
    assert 8 * v >= 5 * upper(g)
    # One reservation per long detour. Treat same-column pairs as
    # a single union. At maximum absolute height every infinite ray
    # traverses the last tested row on its side.
    height = max(abs(y) for x, y in cells)
    assert all(x >= 0 or y != 0 for x, y in cells)
    assert all(x <= cells[-1][0] or y != cells[-1][1] for x, y in cells)
    used = {(0, 0)}
    i = 0
    for n in g:
        bits = set(cells[i + 1 : i + 2 + n])
        if n == 2:
            a, b = ps = cells[i + 1 : i + 3]
            assert a[1] * b[1] > 0
            if a[0] == b[0]:
                c = turn(a, b)
                assert adjacent(c, a) and adjacent(c, b)
                ps.append(c)
            for p in ps:
                bits.update(vertical(p, j) for j in range(1 + height - abs(p[1])))
            assert all(x >= 0 or y != 0 for x, y in bits)
            assert all(x <= cells[-1][0] or y != cells[-1][1] for x, y in bits)
            q = cells[i + 3]
            assert not any(
                q[0] == p[0] and q[1] * p[1] > 0 and abs(q[1]) >= abs(p[1]) for p in ps
            )
        assert not used & bits
        used.update(bits)
        i += 1 + n
    return cells, v


@cache
def library():
    if not __debug__:
        raise RuntimeError("enable assertions")
    data = {}
    for line in Path(__file__).with_name("wide.txt").read_text().splitlines():
        w, steps = line.split()
        cells, v = parse(w, steps)
        data[w] = (cells, v, False)
        data[w[::-1]] = (cells, v, True)
    return data


def fold(w):
    a, g, b = ends(w)
    code = "".join("0SL"[min(i, 2)] for i in g)
    if code not in library():
        return None
    path, v, reverse = library()[code]
    if reverse:
        a, b, g = b, a, g[::-1]
    out = [(x, 0) for x in range(-a, 1)]
    i = 0
    for n in g:
        if n >= 2:
            out += route(path[i + 1], path[i + 2], n)
        if n == 1:
            out.append(path[i + 1])
        i += 1 + min(n, 2)
        out.append(path[i])
    x, y = out[-1]
    out.extend((x + j, y) for j in range(1, b + 1))
    return out[::-1] if reverse else out


if __name__ == "__main__":
    for flags, (_, v, _) in sorted(library().items()):
        for n in (2, 3, 14, 15):
            w = "PPP" + text([(0, 1, n)["0SL".index(x)] for x in flags]) + "PPPP"
            assert audit(w, fold(w)) == v
        print(flags, v)
