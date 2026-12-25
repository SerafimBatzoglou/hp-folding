"""Local closed contact components and opening a priced cycle at a free end."""

from collections import Counter
from random import Random

from check_joined import recount
from priced import fold, maximum, units


def polygons(c, limit=18):
    # Root and orient a cycle at X with the first edge east.
    # No repeated vertex or non-edge contact between cycle vertices.
    directions = ((1, 0), (0, 1), (-1, 0), (0, -1))
    def adj(z):
        return {(z[0] + x, z[1] + y) for x, y in directions}

    path = [(0, 0), (1, 0)]
    used = set(path)
    def visit():
        n = len(path)
        tip = path[-1]
        if n >= 4 and (0, 0) in adj(tip):
            c["cycles"] += 1
            # Every off-cycle neighbor of a cycle H is a P if saturated.
            # At most one X can use the same adjacent P.
            required = Counter(v for x in path[::2] for v in adj(x) - used)
            if all(v == 1 for v in required.values()):
                assert n % 4 == 0
                c["no shared P"] += 1
            elif n % 4 == 2:
                c["odd Y rejected"] += 1
            return
        if n == limit:
            return
        for z in adj(tip) - used:
            if n + abs(z[0]) + abs(z[1]) > limit:
                continue
            if (adj(z) & used) - {tip, (0, 0)}:
                continue
            used.add(z)
            path.append(z)
            visit()
            path.pop()
            used.remove(z)
    visit()
    assert c["odd Y rejected"] and c["no shared P"] > 2


def check(h, p, c):
    n = h[-1] + 1
    hs = set(h)
    assert h[0] == 0 and n % 2 == 0 and n >= 4
    x = {i for i in hs if i % 2 == p}
    assert all(i + 1 not in hs for i in hs)
    assert all(i + 2 not in x for i in x)
    w = "".join("H" if i in hs else "P" for i in range(n))
    use = h[1:] if p else h[:-1]
    u = "".join(a for a, _ in units(use, p))
    val, _ = maximum(u)
    pairs = recount(w, fold(w, use, p, join=True))
    end = (0, n - 1)
    assert end in pairs
    inside = sum(i in use and j in use for i, j in pairs)
    assert inside >= val // 2
    c["walks"] += 1
    c["inner contacts"] += inside
    c["seam at three"] += n + use[0] - use[-1] == 3
    m = len(x)
    if len(h) != 2 * m:
        return
    s = u.count("S")
    if m >= 2:
        # W >= 3m/4 - s/m. The empty inner matching at m=1 is separate.
        assert 2 * m * val >= 3 * m * m - 4 * s
    if m % 4 in (0, 2, 3) or 4 * s < m:
        assert 8 * (val // 2 + 1) >= 3 * min(m * m, 2 * m + 1)
        c["balanced guarantees"] += 1


def main():
    c = Counter()
    polygons(c)
    print(c, flush=True)
    for n in range(4, 23, 2):
        def visit(h):
            word = h + [n - 1]
            for p in (0, 1):
                if all(i % 2 != p or i + 2 not in word for i in word):
                    check(word, p, c)
            for a in range(h[-1] + 2, n - 2):
                visit(h + [a])
        visit([0])
    print(c, flush=True)

    rng = Random(417113)
    for a in range(600):
        m = rng.randint(2, 64)
        p = a % 2
        middle = list("X" * (m - 1) + "Y" * (m - 1))
        rng.shuffle(middle)
        seq = ["XY"[p]] + middle + ["YX"[p]]
        h = [0]
        for i, j in zip(seq, seq[1:]):
            gap = 3 if i != j else 2 if i == "Y" else 4
            h.append(h[-1] + gap + 2 * rng.choice([0, 0, 0, 1, 7]))
        check(h, p, c)
    print(c)


if __name__ == "__main__":
    main()
