"""Replay the mixed interval traces using signed inequalities and lifted indices.

Does not import the search code or invoke Lean. In each implication, replay
the actual arc boundaries, not the solver's dynamic programming states.
"""

from collections import Counter
from pathlib import Path


def replay(rows, n, a, t, marks):
    claims, opens = [], []
    count = Counter()

    # Interpret a triple as left minus right <= cost, or None for false.
    def opposite(edge):
        u, v, b = edge
        return v, u, -b - 1

    def bound(u, closed_u, v, closed_v, cost):
        return (
            u % n + n * closed_u,
            v % n + n * closed_v,
            cost + a * (v // n - u // n),
        )

    for index, line in enumerate(rows):
        i, j, b, rule, *args = map(int, line.split())
        claim = None if i == 99 else (j, i, b - 64)
        scope = set()

        def use(ref):
            assert 0 <= ref < index
            scope.update(opens[ref])
            return claims[ref]

        count["instructions"] += 1
        if rule == 0:
            assert i == j and b == 64
        elif rule == 1:
            i, x, c, y, d = marks[args[0]]
            assert claim == bound(i, x, y, d, c)
        elif rule == 2:
            z, p = args
            assert 0 <= z < n
            assert (
                claim
                == [
                    bound(z, 0, z, 1, 0),
                    bound(z, 1, z, 0, 2),
                    bound(z, 1, z + 1, 0, 1),
                    bound(z, 0, z + 1, 0, 0),
                    bound(z, 1, z + 1, 1, 0),
                    bound(z, 1, z + 2, 0, 0),
                ][p]
            )
        elif rule == 5:
            i, j = args
            assert 0 <= i < n and i < j and j - i == n + 1 - t
            assert claim == bound(j, 0, i, 1, t - 1)
        elif rule == 6:
            scope.add(index)
        elif rule in (7, 9):
            u, v, c = use(args[0])
            w, r, d = use(args[1])
            assert u == r
            if rule == 7:
                assert claim == (w, v, c + d)
            else:
                assert claim is None and w == v and c + d < 0
        elif rule == 8:
            u, v, c = use(args[0])
            assert u == v and c < 0 and claim is None
        elif rule == 10:
            f, g, l, r = args
            assert claim is None and use(f) is None and use(g) is None
            assert claims[l] == opposite(claims[r])
            assert (
                l in opens[f]
                and r in opens[g]
                and l not in opens[g]
                and r not in opens[f]
            )
            scope.remove(l)
            scope.remove(r)
            count["splits"] += 1
        else:
            assert rule == 11
            origin, d, *steps = args
            assert 0 <= origin < n and d in (0, 1) and len(steps) % 3 == 0
            low, high = origin, origin + n
            total = 0
            implicit = 0
            count["routes"] += 1
            count["max blocks"] = max(count["max blocks"], len(steps) // 3)
            for off in range(0, len(steps), 3):
                k, w, ref = steps[off : off + 3]
                assert min(k, w) > 0
                if d:
                    l, r = low, low + w
                    low = r
                    high -= k - 1
                else:
                    l, r = high - w, high
                    high = l
                    low += k - 1
                assert low <= high
                assert ref > 0
                pay = bound(l, 1, r, 0, -k)
                if ref == 1:
                    implicit += 1
                    assert opposite(claim) == pay
                else:
                    u, v, b = use(ref - 2)
                    assert (u, v) == pay[:2] and b <= pay[2]
                total += k
                d = 1 - d
                count["blocks"] += 1
            assert total == t and implicit == int(claim is not None)
        claims.append(claim)
        opens.append(scope)
    assert claims[-1] is None and not opens[-1]
    return count


def test(rows, n, a, t, marks):
    c = replay(rows, n, a, t, marks)
    for op in (1, 2, 5, 7, 11):
        i = next((i for i, r in enumerate(rows) if int(r.split()[3]) == op), None)
        if i is None:
            continue
        parts = rows[i].split()
        k = 6 if op == 11 else 2
        parts[k] = str(int(parts[k]) + 1)
        try:
            replay(rows[:i] + [" ".join(parts)] + rows[i + 1 :], n, a, t, marks)
        except AssertionError:
            c["rejected"] += 1
        else:
            raise RuntimeError("accepted corruption")
    del c["max blocks"]
    c["proofs"] += 1
    return c


if __name__ == "__main__":
    import re

    assert __debug__
    allchecks = Counter()
    for n, a, t, L in [
        (17, 25, 13, 13),
        (17, 27, 13, 10),
        (18, 25, 13, 9),
        (18, 30, 13, 7),
        (15, 24, 11, 9),
        (15, 25, 11, 6),
        (14, 25, 11, 8),
        (14, 27, 11, 7),
        (14, 28, 11, 6),
        (17, 23, 12, 9),
        (17, 26, 12, 7),
        (16, 24, 12, 9),
        (19, 25, 13, 15),
    ]:
        src = Path(f"SquareFold/MixedN{n}A{a}K{t}L{L}.lean").read_text()
        expected = {(0, 0)} | {(i, h) for i in range(1, n) for h in range(L + 1)}
        for m in re.finditer(
            r'Cell (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) := by\s+intro X Y w q l r\s+mixed_replay w q \[l,r\] "([^"]+)"',
            src,
        ):
            size, amount, take, cap, i, h = map(int, m.groups()[:6])
            assert (size, amount, take, cap) == (n, a, t, L)
            expected.remove((i, h))
            marks = [(i, 1, h - L - 1, i + 1, 0)]
            marks.insert(0, (0, 1, -h, 1, 0) if h else marks[0])
            allchecks += test(m[7].splitlines(), n, a, t, marks)
        assert not expected
    print(allchecks)
