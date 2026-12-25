"""Replay exchange and adjacent geometry from real optimizer offers."""
from collections import Counter, defaultdict
from itertools import product
from random import Random

from check_row_edits import cases, force, run, times
from check_row_joins import stretch
import adjacent
import corners
import exchange

EXCHANGE = {100, 101, 161}
PAIRS = {109, 110, 140, 148, 149, 150, 151}


def contacts(k, t, u, c, d, keep):
    if not k:
        return {(0, t), (u, t), (u, c), (t, d)}
    required = {(0, t), (t, u), (t, d)}
    if u+1 < c:
        required.add((u, c))
    if d+1 in keep:
        required.add((u, d+1))
    return required


def physical(requests):
    rng = Random(100161)
    seen = Counter()
    stats = Counter()
    fees = {}
    for line in run("CheckRowEdits"):
        _, tag, _, bonus, *_ = line.split()
        fees[int(tag)] = int(bonus)
    for tag, word, table, price in cases():
        if tag not in EXCHANGE | PAIRS:
            continue
        k = int(tag in PAIRS)
        for keep in (times(word), stretch(word, rng), stretch(word, rng)):
            name = "pair" if k else "exchange"
            sites, marks, tags, dummy = force(word, table, price, name, keep)
            _, u, d, n = sites
            assert marks == ([0, d, d+2, n] if n > d+2 else [0, d, n])
            assert dummy == ({d+2} if n > d+2 else set())
            assert tags[0][0] == name
            if k:
                _, t, w, c, end = tags[0][1]
                assert t == keep[1+(word[0] in (5, 15))]
                if word[1] in (2, 3, 5, 7, 13, 15, 17):
                    assert c == keep[keep.index(u)+1+(word[1] in (5, 15))]
                    assert u+3 <= c <= d-3
                else:
                    assert c == u+1 and d+1 in keep
                    stats["one-step fallback"] += 1
                assert t+3 <= u and 3 <= t
            else:
                _, w, t, c, end = tags[0][1]
                pos = keep.index(u)
                assert [t, c] == keep[pos+1:pos+3] and u+3 <= t and t+2 <= c
            assert end == d and w == u and c+3 <= d
            edges = contacts(k, t, u, c, d, keep)
            assert len(edges) >= fees[tag]
            assert all(a in keep and b in keep and a+1 < b for a, b in edges)
            requests[k, t, u, c, d, n].update(edges)
            seen[tag] += 1
            stats["dummy"] += bool(dummy)
    assert set(seen) == EXCHANGE | PAIRS and all(stats.values())
    assert stats["one-step fallback"] and stats["dummy"]
    print("forced", seen.total(), "tags", dict(seen), "cases", dict(stats), flush=True)


def main():
    requests = defaultdict(set)
    physical(requests)
    # Vary the three adjustable depths independently, beyond the physical sample.
    for k, a, b, g, f, tail in product(range(2), (2, 76), (3, 79), (2, 84), (3, 81), (2, 68)):
        if k == 0:
            u, t = a, a+b
            c = t+g
        else:
            t = a+1
            u, c = t+b, t+b+g+1
        d = c+f
        requests[k, t, u, c, d, d+tail].update(contacts(k, t, u, c, d, {d+1}))
    samples = "".join(" ".join(map(str, row))+"\n" for row in requests)
    results = run("CheckTrackTurns", samples)
    stats = Counter()
    for ((k, t, u, c, d, n), edges), line in zip(requests.items(), results, strict=True):
        numbers = iter(map(int, line.split()))
        pts = list(zip(numbers, numbers, numbers, strict=True))
        expected = list(adjacent.pair(t, u, c, d) if k else exchange.exchange(u, t, c, d))
        pins = [0, d, d+2]
        if n > d+2:
            pins.append(n)
            expected.extend(list(corners.walk(2, n-d-2, "O", n-d-3))[1:])
        assert pts == [(x, y, -z) for x, y, z in expected], (k, t, u, c, d, n)
        assert len(pts) == len(set(pts)) == n+1
        assert all(pts[v] == (i, i, 0) for i, v in enumerate(pins))
        assert all(x <= y and z <= 0 and 0 <= x+y < 4 for x, y, z in pts[:d+2])
        assert all(x <= y and z <= 0 and 0 <= x+y < 2*(len(pins)-1) for x, y, z in pts[:-1])
        def near(i, j):
            return sum(abs(x-y) for x, y in zip(pts[i], pts[j])) == 1
        assert all(near(i, i+1) for i in range(n))
        assert all(a+1 < b and near(a, b) for a, b in edges)
        stats["contacts"] += len(edges)
        stats["positions"] += len(pts)
        stats["pair" if k else "exchange"] += 1
    print("distinct Lean drawings", len(requests), dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
