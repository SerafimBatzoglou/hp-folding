"""Saturated endpoints and the two-plain-run exception to the averaging test."""

from collections import Counter
from itertools import combinations, product
from random import Random
from balance import mask, slots, stats
from check_balance import optimal
from check_turns import audit
from capacity import fold
from strip import score


def adj(z):
    x, y = z
    return {(x - 1, y), (x + 1, y), (x, y - 1), (x, y + 1)}


def neighborhood(c):
    # Place Y at zero, fix the direction of its single backbone step.
    y = (0, 0)
    p = (-1, 0)
    x0 = adj(y) - {p}
    for xend in [None, *sorted(x0)]:
        # None also covers an X endpoint elsewhere. Any pair of these X
        # sites with a common neighbor forces the latter to be an H.
        outer = set().union(*(adj(x) for x in x0)) - {y}
        for bits in product((0, 1), repeat=len(outer)):
            ys = {y} | {q for q, b in zip(sorted(outer), bits) if b}
            c["endpoint trials"] += 1
            if any(len(ys & adj(x)) != 2 + (x == xend) for x in x0):
                continue
            if any(len(adj(q) & x0) > 1 for q in outer - ys):
                continue
            c["end survivors"] += 1
            assert xend == (1, 0) and ys == {y, (1, -1), (1, 1)}
            # Try all locations and outside X neighbors of a second Y at p.
            for z in adj(p) - {y}:
                for extra in combinations(sorted(adj(z) - {p}), 2):
                    c["short trials"] += 1
                    xs = x0 | set(extra)
                    more = ys | {z}
                    if p in xs or any(len(adj(x) & more) > 2 + (x == xend) for x in xs):
                        continue
                    if any(len(adj(v) & xs) > 2 + (v == y) for v in more):
                        continue
                    # Every other neighbor of p is unavailable to a Y.
                    if any(len(adj(v) & xs) > 1 for v in adj(p) - {y, z}):
                        continue
                    raise AssertionError((ys, z, xs))


def two_runs(c):
    for k in range(4, 151):
        m = 4 * k + 2
        n = 2 * m + 4
        u = (m + 4) // 2
        # In each row choose the start giving the shorter forward distance.
        # The four starts give two length-u intervals per row.
        for d in range(u + 1, n // 2 + 1):
            for e in range(u + 1, n // 2 + 1):
                hit = u + max(0, min(d + u, e + u) - max(d, e))
                hit -= 1 + int(d == e)
                assert (m + 4) ** 2 - 4 < n * hit
                c["two runs"] += 1
                if k <= 11:
                    p = set(range(u)) | set(range(d, d + u))
                    q = set(range(u)) | set(range(e, e + u))
                    vals = [
                        len({(i + t) % n for i in p} & q)
                        - len({t, (d + t) % n} & {0, e})
                        for t in range(n)
                    ]
                    assert vals[0] == hit
                    assert sum(vals) == (m + 4) ** 2 - 4
                    assert min(vals) < u + 1
                    c["all shifts"] += 1


def reruns(c):
    rng = Random(350913)
    for d in (1, 2):
        for _ in range(250):
            m = 4 * rng.randint(1, 12) + 2
            x = m + d
            y = m
            paired = rng.choice([True, False])
            letters = ["X"] * x + ["Y"] * (m // (2 if paired else 1))
            rng.shuffle(letters)
            if rng.randrange(4) == 0:
                # Include lists with very few plain runs.
                letters.sort()
                a, b = sorted(rng.sample(range(len(letters)), 2))
                letters = letters[:a] + letters[a:b][::-1] + letters[b:]
            token = "".join("XX" if a == "X" else "Y" * (1 + paired) for a in letters)
            opt = optimal(token)
            assert opt >= stats(token)
            if d == 2:
                for s in [False, True]:
                    u = mask(token, slots(token, s))
                    length = max(map(len, "".join(map(str, u * 2)).split("1")))
                    assert 2 * opt + 1 >= min(2 * m, m + length)
                assert 4 * opt >= 3 * (m + 1)
            h = []
            for i, v in enumerate(letters):
                if not i:
                    h = [0]
                else:
                    if v != letters[i - 1]:
                        gap = 3 if paired else 5
                    else:
                        gap = 2 if v == "Y" else 4 if paired else 6
                    h.append(h[-1] + gap + 2 * rng.choice([0, 0, 3]))
                if v == "Y" and paired:
                    h.append(h[-1] + 2)
            p = int(letters[0] == "Y")
            w = "".join("H" if i in h else "P" for i in range(h[-1] + 1))
            if paired:
                v = 2 * audit(w, p, False, c)
            else:
                v = score(w, fold(w, h, p))
            assert v >= opt
            assert 8 * v >= 3 * (2 * m + d)
            c["physical"] += 1


if __name__ == "__main__":
    c = Counter()
    neighborhood(c)
    two_runs(c)
    reruns(c)
    print(c)
