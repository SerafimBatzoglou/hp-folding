"""Replay the interval traces using signed inequalities and lifted indices.

Does not import the search code or invoke Lean. In each implication, replay
the actual arc boundaries, not the solver's dynamic programming states.
"""

from collections import Counter
from pathlib import Path


def replay(rows, n, a, h, gap=0):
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
            assert claim == ((n + gap - 1, 0, 0) if gap else (n, 1, -h))
        elif rule in (2, 3, 4, 5):
            z = args[0]
            assert 0 <= z < n
            if rule == 2:
                assert claim == (z, z + n, 0)
            if rule == 3:
                assert claim == (z + n, z, 1)
            if rule == 4:
                assert claim == bound(z, True, z + 1, False, 0)
            if rule == 5:
                closed = args[1]
                assert closed in (0, 1)
                assert claim == bound(z + n - 11, closed, z, closed, 12)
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
                last = off + 3 == len(steps)
                if d:
                    l, r = low, low + w
                    L, R = off == 0, not last
                    low = r
                    high -= k - 1
                else:
                    l, r = high - w, high
                    L, R = not last, off == 0
                    high = l
                    low += k - 1
                assert low <= high
                if ref == 0:
                    assert k <= h and any(t % n == 0 for t in range(l, r))
                else:
                    # Need low prefix plus the requested supply and two
                    # possible trims to be at most the high prefix.
                    pay = bound(l, not L, r, R, -k - L - R)
                    if ref == 1:
                        implicit += 1
                        assert opposite(claim) == pay
                    else:
                        u, v, b = use(ref - 2)
                        assert (u, v) == pay[:2] and b <= pay[2]
                total += k
                d = 1 - d
                count["blocks"] += 1
            assert total == 12 and implicit == int(claim is not None)
        claims.append(claim)
        opens.append(scope)
    assert claims[-1] is None and not opens[-1]
    return count


if __name__ == "__main__":
    assert __debug__
    peaks = [(15, 27, 7), (14, 28, 7), (14, 29, 6)]
    gaps = [(13, 29, 6), (13, 30, 5), (14, 28, 5), (16, 27, 4)]
    extra = [
        (15, 26, 8, 0),
        (14, 26, 10, 0),
        (14, 25, 0, 6),
        (14, 27, 7, 0),
        (15, 27, 5, 0),
        (15, 27, 0, 4),
        (14, 28, 0, 4),
        (14, 27, 0, 4),
        (15, 28, 0, 3),
        (14, 29, 0, 3),
    ]
    for n, a, h, gap in (
        [(n, a, h, 0) for n, a, h in peaks] + [(n, a, 0, g) for n, a, g in gaps] + extra
    ):
        tag = "Gap" if gap else ""
        name = f"Nested{tag}{n}A{a}"
        if (n, a, h, gap) in extra:
            name = f"NestedX{n}A{a}H{h}G{gap}"
        text = Path(f"SquareFold/{name}.lean").read_text()
        rows = text.split('nested_replay p q m "')[1].split('"')[0].strip().splitlines()
        print(n, a, h, gap, replay(rows, n, a, h, gap))
        for code in (1, 7, 11):
            bad = rows.copy()
            k = next(i for i, x in enumerate(rows) if x.split()[3] == str(code))
            y = bad[k].split()
            pos = 6 if code == 11 else 2
            y[pos] = str(int(y[pos]) + 1)
            bad[k] = " ".join(y)
            try:
                replay(bad, n, a, h, gap)
            except AssertionError:
                pass
            else:
                raise RuntimeError(f"accepted a changed rule {code}")
