"""Check and expand flexible end layouts recorded in short.txt."""
from functools import cache
from pathlib import Path
from random import Random
from checks import adjacent, audit
from rows import ends
from wide import D
from ports import upper
from strip_check import text


def shift(a, s, k=1):
    return a[0], a[1] + s * k


def corner(a, b, s):
    return a[0] + s, max(a[1], b[1]) if s > 0 else min(a[1], b[1])


def expand(a, b, s, n):
    if n == 2:
        return [a, b]
    if a[0] == b[0]:
        c = corner(a, b, s)
        if a[1] * s < b[1] * s:
            return [a] + expand(c, b, s, n - 1)
        return expand(a, c, s, n - 1) + [b]
    k = (n + int(adjacent(shift(a, s), b))) // 2
    return [shift(a, s, j) for j in range(k)] + [
        shift(b, s, j) for j in reversed(range(n - k))
    ]


def validate(w, data):
    g = ["0SL".index(x) for x in w]
    route = iter(data)
    cells = [(0, 0)]
    signs = []
    for n in g:
        signs.append({"+": 1, "-": -1}[next(route)] if n == 2 else 0)
        for _ in range(1 + n):
            x, y = cells[-1]
            dx, dy = D[int(next(route))]
            cells.append((x + dx, y + dy))
    assert next(route, None) is None
    v = audit(text(g), cells)
    assert 3 * v >= 2 * upper(g), (w, v, upper(g))
    # All H and P bases lie within this box. Two distinct reservations
    # that intersect have an intersection within the box.
    left, right = min(x for x, _ in cells) - 1, max(x for x, _ in cells) + 1
    low, high = min(y for _, y in cells), max(y for _, y in cells)
    used = {(x, 0) for x in range(left, 1)}
    i = 0
    for n, s in zip(g, signs):
        ps = cells[i + 1:i + 1 + n]
        reserved = set(ps)
        if n == 2:
            a, b = ps
            if a[0] == b[0]:
                c = corner(a, b, s)
                assert adjacent(c, a) and adjacent(c, b)
                ps.append(c)
            for x, y in ps:
                for z in range(low, high + 1):
                    if s * (z - y) >= 0:
                        reserved.add((x, z))
        assert not used & reserved
        used.update(reserved)
        i += 1 + n
        assert cells[i] not in used
        used.add(cells[i])
    x, y = cells[-1]
    assert not used & {(j, y) for j in range(x + 1, right + 1)}
    return cells, signs, v


@cache
def library():
    if not __debug__:
        raise RuntimeError("enable assertions")
    out = {}
    for line in Path(__file__).with_name("short.txt").read_text().splitlines():
        w, seq = line.split()
        entry = validate(w, seq)
        assert w not in out
        out[w] = entry, False
        if w != w[::-1]:
            out[w[::-1]] = entry, True
    return out


def fold(word):
    left, g, right = ends(word)
    w = "".join("0SL"[min(n, 2)] for n in g)
    if w not in library():
        return None
    (path, signs, _), reverse = library()[w]
    if reverse:
        left, right, g = right, left, g[::-1]
    out = [(x, 0) for x in range(-left, 1)]
    i = 0
    for n, s in zip(g, signs):
        if n == 1:
            out.append(path[i + 1])
        if n >= 2:
            out.extend(expand(path[i + 1], path[i + 2], s, n))
        i += min(n, 2) + 1
        out.append(path[i])
    x, y = path[-1]
    out.extend((x + j, y) for j in range(1, right + 1))
    return out[::-1] if reverse else out


if __name__ == "__main__":
    rng = Random(7199)
    for w, ((_, _, v), _) in sorted(library().items()):
        for n in (2, 3, 4, 5, 0, 0):
            g = [(0, 1, n or rng.randrange(2, 130))["0SL".index(x)] for x in w]
            word = "P" * rng.randrange(12) + text(g) + "P" * rng.randrange(12)
            assert audit(word, fold(word)) == v
        print(w, v)
