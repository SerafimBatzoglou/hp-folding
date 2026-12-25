"""Alternate finite proof, direct interval enumeration and physical audit."""

from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random
from sparse import realize
from strip import score
from sync_arms import plan
from weighted import optimize, possibilities


def replay(start):
    # Store each candidate's unused words and surplus over CONSUMED gaps.
    # Use step lengths 2 and 4 instead of the induction verifier's alphabet.
    tax = 2 if start == 0 else 0
    root = (0, frozenset([((), (), start, 0)]))
    pending = [root]
    seen = {root}
    exits = 0
    for diff, records in pending:
        for step in (2, 4):
            d = diff + (step if diff <= 0 else -step)
            todo = [
                (x + (step,), y, f, s) if diff <= 0 else (x, y + (step,), f, s)
                for x, y, f, s in records
            ]
            best = {}
            while todo:
                x, y, f, s = todo.pop()
                if (x, y, f) in best and best[x, y, f] >= s:
                    continue
                best[x, y, f] = s
                if not x or not y:
                    continue
                for i, j, g, reward, _ in possibilities(x, y, 0, 0, f):
                    a, b = x[i:], y[j:]
                    v = s + 3 * reward - 2 * (i + j)
                    need = abs(d - sum(a) + sum(b)) + 2 * (g != 3) - tax
                    if v >= need:
                        break
                    todo.append((a, b, g, v))
                else:
                    continue
                break
            else:
                assert any(
                    s + abs(d) + tax >= 2 * (len(x) + len(y))
                    for (x, y, f), s in best.items()
                )
                candidates = frozenset(
                    (*k, v) for k, v in best.items() if max(len(k[0]), len(k[1])) <= 2
                )
                assert candidates
                state = d, candidates
                if state not in seen:
                    pending.append(state)
                    seen.add(state)
                continue
            exits += 1
    print("replay", start, "states", len(seen), "exits", exits)


def direct(word):
    # Enumerate entire arms and every pair of group boundaries.
    n = len(word) + 2 + len(word) % 2
    pos = [i for i, c in enumerate(word) if c == "H"]
    hs = pos + [i + n for i in pos]

    @lru_cache(None)
    def group(i, j):
        left = [k for k in hs if i <= k < j and not (k - i) % 2]
        right = [k for k in reversed(hs) if i < k <= j and not (k - j) % 2]
        x = [b - a for a, b in zip(left, left[1:])]
        y = [a - b for a, b in zip(right, right[1:])]
        best = 1
        for u, a in enumerate(left):
            for v, b in enumerate(right):
                if b < a + 3:
                    continue
                value = 1 + optimize(x[:u], y[:v])[0]
                best = max(best, value)
                for k in hs:
                    if k < a + 3 or k > b - 6 or (k - a) % 2 == 0:
                        continue
                    for t in hs:
                        if k + 3 <= t <= b - 3 and (t - b) % 2:
                            best = max(best, value + group(k, t))
        return best

    return max(
        (group(i, j) for i in pos for j in hs if 3 <= j - i <= n - 3 and (j - i) % 2),
        default=0,
    )


def audit(word, slow, stats):
    val, pairs, steps = plan(word)
    if slow:
        assert direct(word) == val, word
        stats["direct"] += 1
    if not pairs:
        assert not val
        return
    walk = realize(len(word), pairs, steps)
    points = [i for i, c in enumerate(word) if c == "H"]
    actual = sum(
        abs(walk[i][0] - walk[j][0]) + abs(walk[i][1] - walk[j][1]) == 1
        for i in points for j in points if j > i + 1
    )
    assert val <= actual == score(word, walk)
    stats["drawings"] += 1
    stats.update(m.kind for m in steps)


if __name__ == "__main__":
    replay(0)
    replay(3)
    stats = Counter()
    for n in range(11):
        for w in product("HP", repeat=n):
            audit("".join(w), True, stats)
    rng = Random(3891)
    for i in range(800):
        n = rng.randrange(6, 16 if i < 200 else 81)
        audit("".join(rng.choices("HP", k=n)), i < 200, stats)
    print(stats)
