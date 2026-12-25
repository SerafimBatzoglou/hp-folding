"""Induction table, independent closure and physical square HP checks."""

from collections import Counter
from itertools import product
from random import Random

from check_arm_weights import moves
from check_joined import recount
from sync_arms import synced

# Entries are lower bounds with respectively no, left, right and both rays.
V = dict(A=(0, 0, 0, 0), B=(1, 1, 1, -1), C=(1, 1, -1, -1),
         D=(2, 0, 0, 0), E=(0, 0, -2, -2), F=(1, -1, -1, -1))
for k in "CE":
    a, b, c, d = V[k]
    V[k.lower()] = (a, c, b, d)

RULES = {
    "00A": "BCcF", "00B": "ADDA", "01C": "AEDA", "01D": "AEcA",
    "02E": "CEFA", "11A": "BEeF", "11F": "AEeA",
    "12A": "CEcA", "12C": "CEAA", "22A": "FAAA", "22F": "ACcA",
}


def mirror(key):
    a, b, k = key
    return b + a + (k.swapcase() if k in "CEce" else k)


def check_table():
    count = 0
    for key, row in RULES.items():
        a, b, k = key
        for letter, (x, y) in zip(row, product((2, 3), repeat=2)):
            r, s = max(0, int(a) + 2 * x - 5), max(0, int(b) + 2 * y - 5)
            fee = int(max(r, s) == 3)
            target = str(min(2, r)) + str(min(2, s)) + letter
            if r > s:
                target = mirror(target)
            assert target in RULES, (key, x, y, target)
            z = [-100] * 4
            for mask, v in enumerate(V[k]):
                for i, j, g, reward in moves((x,), (y,), mask):
                    assert i == j == 1
                    for goal in range(4):
                        if g & goal == goal:
                            z[goal] = max(z[goal], v + reward - 3 + fee)
            assert all(i >= j for i, j in zip(z, V[letter]))
            count += 1
    print("printed transitions", count)


def independent():
    # No table or moves imported from the algorithm in this second induction.
    # Keep exact outgoing masks, indexed by the two booleans for free rays.
    initial = (0, 0, ((True, True, 0),))
    todo, seen = [initial], {initial}
    count = 0
    for a, b, old in todo:
        for short, other in product((True, False), repeat=2):
            c = a + 1 if not short else max(0, a - 1)
            d = b + 1 if not other else max(0, b - 1)
            cost = int(c > 2 or d > 2)
            opt = {}

            def add(u, v, score):
                opt[u, v] = max(opt.get((u, v), -100), min(5, score + cost))

            for l, r, z in old:
                add(l or short or not other, r or other or not short, z - 1)
                if l and (r or other):
                    add(short, False, z + 1)
                if r and (l or short):
                    add(False, other, z + 1)
            assert max(opt.values()) >= 0
            new = tuple(sorted((l, r, z) for (l, r), z in opt.items() if z >= -5))
            state = min(c, 2), min(d, 2), new
            if state not in seen:
                todo.append(state)
                seen.add(state)
            count += 1
    print("independent states", len(seen), "steps", count)


def lists(w):
    n = len(w) + 2 + len(w) % 2
    x, y = sorted(([i for i, a in enumerate(w) if a == "H" and i % 2 == p]
                   for p in (0, 1)), key=len, reverse=True)
    gaps = [[(j - i) % n or n for i, j in zip(s, s[1:] + s[:1])] for s in (x, y)]
    return x, y, gaps


def eligible(w, c):
    x, y, gaps = lists(w)
    a, m = len(x), len(y)
    if m < 2:
        return
    u = sum(p == q == "H" for p, q in zip(w, w[1:]))
    ends = [sum(i in arm for i in (0, len(w) - 1)) for arm in (x, y)]
    upper = min(2 * a + ends[0], 2 * m + ends[1])
    g = (3 * upper + 7) // 8
    q = (2 * g + 2) // 3
    if u and (q - 1) * (m + a) + u >= m * a:
        return
    limit = q - 1 if u else (m + 1) // 2
    for arm in gaps:
        for i in range(len(arm)):
            t = 0
            for length in range(limit):
                t += 1 if arm[(i + length) % len(arm)] > 2 else -1
                if t > 2:
                    return
    if u:
        n = len(w) + 2 + len(w) % 2
        exclusions = []
        for i, first in enumerate(x):
            last = x[(i + q - 1) % a]
            span = (last - first) % n
            forbidden = [z for z in y if (z - first) % n < span or
                         (first - z) % n == 1 or (z - last) % n == 1]
            exclusions.append(len(forbidden))
        assert sum(exclusions) <= (q - 1) * m + u and min(exclusions) <= m - q
    score = len(recount(w, synced(w)))
    assert score >= g, (w, score, g)
    c["HH" if u else "no HH"] += 1
    c["contacts"] += score
    c["both have isolated H"] += all(any(arm[i - 1] > 2 and d > 2
                                          for i, d in enumerate(arm)) for arm in gaps)
    c["fails earlier five-gap condition"] += any(
        any(sum(t > 2 for t in (arm * 2)[i:i + min(len(arm), 5)]) > 2
            for i in range(len(arm))) for arm in gaps)


def audit():
    c = Counter()
    for n in range(4, 14):
        for w in product("HP", repeat=n):
            eligible("".join(w), c)
    print(c, flush=True)
    rng = Random(420311)
    for hh in (False, True):
        for _ in range(360):
            h = []
            i = rng.randrange(3)
            # Blocks of H's separated by two steps, with occasional singletons.
            for r in range(2 * rng.randint(2, 8)):
                count = rng.choice([3, 4, 5, 1] if r % 2 else [3, 4, 5])
                if not r and hh:
                    count += 11
                for j in range(count):
                    h.append(i)
                    i += 2
                i += rng.choice([1, 3, 5] + ([-1] * 4 if hh else []))
            hs = set(h)
            w = "".join("H" if i in hs else "P" for i in range(h[-1] + 1 + rng.randrange(4)))
            eligible(w, c)
    # Scattered isolated sites on both lists, well past the small-count theorem.
    for j in range(180):
        h = []
        i = rng.randint(0, 2)
        for r in range(12):
            k = 1 if r in (2, 7) else rng.randint(4, 7)
            for _ in range(k):
                h.append(i)
                i += 2
            i += rng.choice([1, 3, 9])
        hs = set(h)
        w = "".join("H" if i in hs else "P" for i in range(h[-1] + 1))
        before = c["both have isolated H"]
        eligible(w, c)
        assert c["both have isolated H"] > before
    print(c)


if __name__ == "__main__":
    check_table()
    independent()
    audit()
