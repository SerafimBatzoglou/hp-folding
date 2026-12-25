"""Independent geometric checks. Run python3 -B checks.py with assertions enabled."""

from itertools import product
from rows import bounds, hairpin, diamond, solve, score


def adjacent(p, q):
    x, y = p[0] - q[0], p[1] - q[1]
    return max(abs(x), abs(y), abs(x - y)) == 1


def audit(w, path):
    assert len(path) == len(w) and len(set(path)) == len(path), (w, path)
    assert all(adjacent(x, y) for x, y in zip(path, path[1:])), (w, path)
    h = [i for i, a in enumerate(w) if a == "H"]
    return sum(i + 1 < j and adjacent(path[i], path[j]) for j in h for i in h if i < j)


def test(w):
    a, b, u = bounds(w)
    x, y = audit(w, hairpin(w)), audit(w, diamond(w))
    if "HH" not in w and w.count("H") >= 4:
        assert 7 * max(x, y) >= 4 * u + 1
        if sum(w[i : i + 3] == "HPH" for i in range(len(w))) <= 1:
            assert 3 * y >= 2 * u
    assert a <= x <= u and b <= y <= u, (w, a, b, u, x, y)
    path = solve(w)
    v = audit(w, path)
    assert max(x, y) <= v <= u and score(w, path) == v
    return v, u


def maps(n):
    """All contact maps of walks up to rotation and translation."""
    if n < 2:
        yield 0
        return
    path = [(0, 0), (1, 0)]

    def extend(m):
        i = len(path)
        if i == n:
            yield m
            return
        x, y = path[-1]
        for dx, dy in product(range(-1, 2), repeat=2):
            p = (x + dx, y + dy)
            if p in path or not adjacent(p, path[-1]):
                continue
            q = sum(1 << (i * n + j) for j, t in enumerate(path[:-1]) if adjacent(p, t))
            path.append(p)
            yield from extend(m | q)
            path.pop()

    yield from extend(0)


def exact(n):
    seen = set(maps(n))
    for w in map("".join, product("HP", repeat=n)):
        m = sum(
            1 << (i * n + j)
            for i in range(n)
            for j in range(i - 1)
            if w[i] == w[j] == "H"
        )
        best = max((m & c).bit_count() for c in seen)
        x, u = test(w)
        assert x <= best <= u, (w, x, best, u)
        if "HH" not in w:
            assert 7 * x >= 4 * best
    return len(seen)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for n in range(11):
        print("length", n, "maps", exact(n))
    count = 0
    for k in range(8):
        for g in product((0, 1, 2, 3, 8), repeat=k):
            w = "PPH" + "".join("P" * j + "H" for j in g) + "PPP"
            test(w)
            count += 1
    print(count, "gap strings verified")
    for m in range(10, 111):
        w = "P" + "HPPHP" * m + "HP"
        x, u = test(w)
        assert 3 * x >= 2 * u
    print("alternating long and single gaps passed")
    for e in ("", "P"):
        for f in ("", "PPP"):
            for g in product((0, 1, 2, 3), repeat=6):
                test(e + "H" + "".join("P" * j + "H" for j in g) + f)
    print("all four tail choices passed")
    for a in (1000, 1001):
        for w in ("HHPPHHPH", "HPHPHPHPH", "HPPHHPPHPH"):
            test(("P" + w + "P").replace("P", "P" * a))
    print("long-gap stress tests passed")
