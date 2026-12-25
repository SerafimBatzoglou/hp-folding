"""Check Lean's link sets and clipping margins on actual circular drawings."""
from collections import Counter
from random import Random

from check_row_opt import run
from check_row_edits import bonus
import arms
import cyclic
import diagonal
import row_bands
import signed_rows


def neighbor(p, q):
    return sum(abs(a-b) for a, b in zip(p, q)) == 1


def centers(n, parity):
    return [(k + (parity ^ layer), k, layer)
            for layer in range(2)
            for k in (range(n) if not layer else reversed(range(n)))]


def grids():
    result = {}
    for line in run("CheckCutGrid"):
        n, width, a, b, *data = map(int, line.split())
        assert n == width
        core = data[:a], data[a:a+b]
        for rev in range(2):
            ids = list(range(n))[::-1 if rev else 1][1:-3]
            assert core[rev] == sorted(ids + [u+n for u in ids])
        edges = {divmod(k, 100) for k in data[a+b:]}
        left, right = centers(n, 0), centers(n, 1)
        # Omit both junctions, where a one-step connector is possible.
        all_edges = {(i, j) for i, p in enumerate(left) for j, q in enumerate(right)
                     if neighbor(p, q)} - {(0, 2*n-1), (2*n-1, 0)}
        assert edges == all_edges and len(edges) == 6*n-4
        result[n] = core, edges
    assert set(result) == set(range(1, 41))
    return result


def check(word, markers, tags, extra, rev, j, grids, stats):
    q = sum(t % 2 for t in markers)
    rotated = markers[j:]+markers[:j]
    a = [t for t in rotated[:q] if t % 2 == 0]
    b = [t for t in rotated[q:] if t % 2]
    assert len(a) == len(b)
    if len(a) < 5:
        stats["short cuts"] += 1
        return
    n = (len(a)-3)//2
    rows = [a[:n]+a[-n:], b[:n]+b[-n:]]
    core, edges = grids[n]
    _, path = cyclic.realize(word, markers, tags, extra, arms.drawer(rev), j, q)
    assert len(path) == len(set(path)) == len(word)
    assert all(neighbor(p, q) for p, q in zip(path, path[1:]))
    for o in range(2):
        assert [path[t] for t in rows[o]] == centers(n, o)
    missing = sum(t in extra for row in rows for t in row)
    base = 0
    for x, y in edges:
        v, w = rows[0][x], rows[1][y]
        assert abs(v-w) > 1 and neighbor(path[v], path[w])
        if v not in extra and w not in extra:
            assert word[v] == word[w] == "H"
            base += 1
    assert base + 3*missing >= 6*n-4
    demand = sum(bonus(ts[i], tags) for o, ts in enumerate(rows)
                 for i in core[rev[o]] if ts[i] in tags)
    assert diagonal.score(word, path) >= base + demand
    stats["drawings"] += 1
    stats["with dummies"] += missing > 0
    stats["positive bonuses"] += demand > 0
    stats["wraps in a track"] += any(ts[i] > ts[i+1] for ts in rows
                                      for i in range(2*n-1) if i != n-1)


def words():
    # Force optional dummies that the dense examples tend to skip.
    sparse = Random(991)
    for _ in range(7):
        sample = "".join(sparse.choice("HPP") for _ in range(121))
    yield sample
    yield "H"*24
    yield "H"*57
    yield "HHPPPHHHPHPPH"*8
    yield "HPPHHPPPHHHPPHPP"*8
    rng = Random(199500)
    for k, p in [(31, .7), (56, .5), (87, .6), (113, .73), (138, .5)]:
        yield "".join("H" if rng.random() < p else "P" for _ in range(k))


def main():
    data, stats = grids(), Counter()
    for word in words():
        keep = cyclic.retain_turns(word)
        rows = signed_rows.choices(keep, row_bands.TABLES)
        pairs = list(signed_rows.plans(rows))
        assert len(pairs) == 64
        for markers, tags, extra, rev in pairs:
            assert all(a < b for a, b in zip(markers, markers[1:]))
            for j in range(len(markers)):
                check(word, markers, tags, extra, rev, j, data, stats)
    assert all(stats[k] for k in ("positive bonuses", "wraps in a track", "with dummies")), stats
    print("widths", len(data), dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
