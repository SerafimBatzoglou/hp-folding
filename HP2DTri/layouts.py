"""Verify and expand the exceptional walks used in THEOREM.md."""
from functools import cache
from pathlib import Path

D = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))


def add(p, d, k=1):
    return p[0] + k * d[0], p[1] + k * d[1]


def adjacent(a, b):
    x, y = a[0] - b[0], a[1] - b[1]
    return max(abs(x), abs(y), abs(x - y)) == 1


def corner(a, b, t):
    d = D[t]
    if add(a, d) == b or add(b, d) == a:
        v = b if add(a, d) == b else a
        return add(v, D[(t - 2) % 6])
    return None


def route(a, b, t, n):
    if n == 2:
        return [a, b]
    c = corner(a, b, t)
    d = D[t]
    if c is not None:
        if add(a, d) == b:
            return [a] + route(c, b, t, n - 1)
        return route(a, c, t, n - 1) + [b]
    m = (n + int(adjacent(add(a, d), b))) // 2
    return [add(a, d, i) for i in range(m)] + [
        add(b, d, i) for i in reversed(range(n - m))
    ]


def decode(w, steps, directions):
    assert w and set(w) <= set("0SL")
    assert set(steps + directions) <= set("012345")
    assert len(directions) == 2 + w.count("L")
    assert len(steps) == len(w) + w.count("S") + 2 * w.count("L")
    path = [(0, 0)]
    for x in steps:
        path.append(add(path[-1], D[int(x)]))
    assert len(set(path)) == len(path)
    first, *signs, last = map(int, directions)
    return path, first, signs, last


def verify(w, steps, directions):
    assert len(w) <= 25
    path, first, signs, last = decode(w, steps, directions)
    # All origins including third bases and first tail sites have
    # both coordinates at most M in absolute value.
    m = len(path) + 1

    def ray(p, t):
        assert max(map(abs, p)) <= m
        return {add(p, D[t], j) for j in range(4 * m + 1)}

    h = [path[0]]
    used = ray(path[0], first)
    i = j = 0
    for k in w:
        n = "0SL".index(k)
        points = set(path[i + 1 : i + n + 1])
        if n == 2:
            a, b = path[i + 1 : i + 3]
            t = signs[j]
            j += 1
            extra = corner(a, b, t)
            if extra is not None:
                assert adjacent(extra, a) and adjacent(extra, b)
                points.add(extra)
            else:
                assert adjacent(add(a, D[t]), b) != adjacent(add(b, D[t]), a)
            points = set().union(*(ray(q, t) for q in points))
        assert points.isdisjoint(used)
        used.update(points)
        i += n + 1
        assert path[i] not in used
        used.add(path[i])
        h.append(path[i])
    assert used.isdisjoint(ray(add(path[-1], D[last]), last))
    score = sum(adjacent(p, q) for i, p in enumerate(h) for q in h[:i]) - w.count("0")
    return path, first, signs, last, score


@cache
def library():
    if not __debug__:
        raise RuntimeError("enable assertions")
    records = {}
    for line in Path(__file__).with_name("mobile.txt").read_text().splitlines():
        w, steps, directions = line.split()
        entry = verify(w, steps, directions)
        assert w not in records
        records[w] = (entry, False)
        if w != w[::-1]:
            records[w[::-1]] = (entry, True)
    return records


def render(left, gaps, right, spec):
    path, first, signs, last = spec
    out = [add(path[0], D[first], j) for j in range(left, -1, -1)]
    i = j = 0
    for n in gaps:
        if n == 1:
            out.append(path[i + 1])
        if n >= 2:
            out.extend(route(path[i + 1], path[i + 2], signs[j], n))
            j += 1
        i += min(n, 2) + 1
        out.append(path[i])
    out.extend(add(path[-1], D[last], j) for j in range(1, right + 1))
    return out


if __name__ == "__main__":
    for w, ((_, _, _, _, score), _) in sorted(library().items()):
        print(w, score)
