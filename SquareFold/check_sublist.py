"""Enumerate every admissible rung, middle partner, and skip on small words."""

from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random
from reflect_runs import runs
from run_groups import estimate
from sparse import realize
from sublist import plan


def direct(word):
    n = len(word) + 2 + len(word) % 2
    h = [i for i, v in enumerate(word) if v == "H"]
    circle = word + "P" * (n - len(word))

    @lru_cache(None)
    def anchored(i, j, left, right):
        total = (j - i) % n
        best = int(total >= 3)
        for a in h:
            d = (a - i) % n
            if not 0 < d < total:
                continue
            for b in h:
                e = (j - b) % n
                if e == 0 or total - d - e < 1 or d % 2 != e % 2:
                    continue
                l = [k for k in range(1, d) if circle[(i + k) % n] == "H"]
                r = [k for k in range(1, e) if circle[(j - k) % n] == "H"]
                if d % 2:
                    if d > 1 and e > 1:
                        best = max(best, 1 + anchored(a, b, True, True))
                    if (d == 1 or left) and (e == 1 or right):
                        best = max(
                            best, 1 + (d > 1) + (e > 1) + anchored(a, b, d == 1, e == 1)
                        )
                else:
                    if d >= 4 and e >= 4:
                        x = left and any(k % 2 and 3 <= k <= d - 3 for k in l)
                        y = right and any(k % 2 and 3 <= k <= e - 3 for k in r)
                        best = max(best, 1 + x + y + x * y + anchored(a, b, True, True))
                    else:
                        best = max(
                            best, 1 + anchored(a, b, d == 2 or left, e == 2 or right)
                        )
                    if right and (left or d == 2):
                        best = max(best, 2 + anchored(a, b, False, e == 2))
                    if left and (right or e == 2):
                        best = max(best, 2 + anchored(a, b, d == 2, False))
                for single, pair, path, free, leftpair in [
                    (d, e, r, right, False),
                    (e, d, l, left, True),
                ]:
                    for k in path:
                        if (pair - k) % 2:
                            continue
                        if single % 2:
                            if min(single - 5, k - 3) < 0:
                                continue
                        elif single < 4 or not (free or k == 2 or single >= 6):
                            continue
                        last = pair - k == 2
                        best = max(
                            best,
                            2
                            + anchored(a, b, last and leftpair, last and not leftpair),
                        )
        return best

    v = max(
        (
            anchored(i, j, True, True) - ((i - j) % n == 1)
            for i in h
            for j in h
            if (j - i) % 2
        ),
        default=0,
    )
    anchored.cache_clear()
    return v


def certificates(n, chosen, v, counts):
    parts = runs(chosen)
    if not parts:
        return
    if all(b - a > 1 for a, b in zip(chosen, chosen[1:])):
        assert 6 * v >= estimate(n, parts)[0]
        counts["selection"] += 1
    sizes = sorted(map(len, parts))
    r = len(parts) // 2
    if r >= 2 and sizes[0] >= 2:
        marks = [
            sum((parts[i][0] - parts[i - 1][-1]) % n == 1 for i in range(p, 2 * r, 2))
            for p in [0, 1]
        ]
        Z = sum(min(len(a), len(b)) for a in parts[0::2] for b in parts[1::2])
        W = Z + r * r - sum(h * (r + 1 - h) for h in marks)
        assert r * v >= W
        lower = sum(sizes[:r]) + (r - 1) // 2
        assert lower <= (W + r - 1) // r
        t = sizes[r - 1]
        assert sum(sizes[:r]) == r * t - sum(max(0, t - x) for x in sizes)
        counts["packets"] += 1


def audit(w, counts, exhaustive=True, selections=False):
    n = len(w) + 2 + len(w) % 2
    v, pairs, moves = plan(w)
    if exhaustive:
        other = direct(w)
        assert v == other, (w, v, other)
        counts["search"] += 1
    if selections:
        h = [i for i, c in enumerate(w) if c == "H"]
        for bits in product((0, 1), repeat=len(h)):
            chosen = [j for j, b in zip(h, bits) if b]
            certificates(n, chosen, v, counts)
    if not pairs:
        assert v == 0
        return
    points = realize(len(w), pairs, moves)
    assert len(set(points)) == len(points) == len(w)
    assert all(
        abs(x - u) + abs(y - v) == 1 for (x, y), (u, v) in zip(points, points[1:])
    )
    contacts = {
        (i, j)
        for i, (x, y) in enumerate(points)
        if w[i] == "H"
        for j, (u, z) in enumerate(points)
        if w[j] == "H" and j >= i + 2 and abs(x - u) + abs(y - z) == 1
    }
    assert len(contacts) >= v
    claimed = {tuple(sorted(p)) for p in pairs if abs(p[0] - p[1]) > 1}
    for (i, j), (a, b), move in zip(pairs, pairs[1:], moves):
        counts[move.kind] += 1
        d, e = len(move.left), len(move.right)
        extras = []
        if move.kind in ("P", "B") and move.left[-1][1] == 1:
            if d > 1:
                extras.append((i, a))
            if e > 1:
                extras.append((j, b))
        if move.kind == "Z":
            extras.append((a, j))
        if move.kind == "z":
            extras.append((i, b))
        if move.kind == "M":
            extras.append(
                (a, (j - 1 - move.right.index((1, move.left[-1][1] - 1))) % n)
            )
        if move.kind == "m":
            extras.append(
                (b, (i + 1 + move.left.index((0, move.right[-1][1] - 1))) % n)
            )
        if move.kind == "H":
            u = move.left.index((0, 1)) + 1
            t = move.right.index((1, 1)) + 1
            if u > 1:
                extras.append((i, (i + u) % n))
            if t > 1:
                extras.append((j, (j - t) % n))
            if u > 1 and t > 1:
                extras.append(((i + u) % n, (j - t) % n))
        claimed.update(tuple(sorted(edge)) for edge in extras)
    assert len(claimed) == v and claimed <= contacts, (
        w,
        pairs,
        moves,
        claimed - contacts,
    )
    counts["walk"] += 1
    counts["claimed"] += v


def check():
    counts = Counter()
    for n in range(12):
        for bits in product("PH", repeat=n):
            audit("".join(bits), counts, selections=True)
    for g in product(range(1, 7), repeat=5):
        audit("H" + "".join("P" * (d - 1) + "H" for d in g), counts)
    rng = Random(886433)
    for _ in range(600):
        audit("".join(rng.choices("HP", k=rng.randrange(5, 31))), counts)
    print(counts)
    for _ in range(500):
        gaps = rng.choices((1, 1, 2, 2, 3, 4, 6, 8, 9, 17), k=rng.randrange(8, 46))
        w = "P" * rng.randrange(5) + "H" + "".join("P" * (d - 1) + "H" for d in gaps)
        audit(w + "P" * rng.randrange(5), counts, False)
    for _ in range(220):
        r = rng.randrange(2, 9)
        w = ["H"]
        selected = [0]
        for k in range(2 * r):
            if k:
                w.extend("P" * rng.choice([0, 0, 2, 4]) + "H")
                selected.append(len(w) - 1)
            for _ in range(rng.randrange(1, 8)):
                w.extend(
                    rng.choices("PH", weights=(4, 1), k=rng.choice([1, 1, 3, 5]))
                    + ["H"]
                )
                selected.append(len(w) - 1)
        w = "".join(w)
        v = plan(w)[0]
        certificates(len(w) + 2 + len(w) % 2, selected, v, counts)
        audit(w, counts, False)
    print(counts)


if __name__ == "__main__":
    check()
