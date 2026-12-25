"""Finite lower bounds for sliding windows of same-parity HP gaps."""

from collections import defaultdict
from functools import lru_cache
from itertools import product
from check_arm_weights import moves
from check_period import consume


def short_proof():
    # A short initial block from clear, then blocks of six without ray promises.
    for n in range(1, 7):
        words = [
            w for w in product((2, 3), repeat=n)
            if max(w[:5].count(3), w[-5:].count(3)) <= 2
        ]
        f = 3 if n < 6 else 0
        v = min(max(consume(x, y, f)) for x in words for y in words)
        assert v * 2 >= n * 3
        print(n, len(words), v)


@lru_cache(None)
def prefixes(x, y, f):
    paths = [(0, 0, f, 0)]
    if x and y:
        for a, b, g, doubled in moves(x, y, f):
            for i, j, h, gain in prefixes(x[a:], y[b:], g):
                paths.append((a + i, b + j, h, gain + doubled // 2))
    return paths


def advance(x, y, records, fee):
    # Both new symbols have already been appended.
    table = {}
    for (i, j, f), w in records.items():
        for a, b, g, gain in prefixes(x[-i - 1 :], y[-j - 1 :], f):
            u, v = i + 1 - a, j + 1 - b
            if u > 2 or v > 2:
                continue
            key = u, v, g
            z = w + 5 * gain - 8 + fee
            if key not in table or table[key] < z:
                table[key] = z

    # When a ray is clear its promise can be discarded.
    cover = {}
    for (i, j, f), w in table.items():
        for g in range(4):
            if g & f == g:
                k = i, j, g
                cover[k] = max(w, cover.get(k, w))
    kept = {
        (i, j, f): w for (i, j, f), w in table.items()
        if not any(
            g != f and g & f == f and cover.get((i, j, g), w - 1) >= w
            for g in range(1, 4)
        )
    }
    return kept, cover


def suffix(word):
    # Symbols 2, 3, 4 mean short, long, marked long.
    # A mark outside the last two positions need only have no window cost.
    return tuple(2 if s == 4 else s for s in word[-4:-2]) + word[-2:]


def flip(t):
    return {(j, i, (f >> 1) + 2 * (f & 1)): w for (i, j, f), w in t.items()}


def certify(marking):
    init = (2,) * 4
    todo = [(init, init, {(0, 0, 3): 0}, 0)]
    seen = defaultdict(list)
    alphabet = (2, 3, 4) if marking else (2, 3)
    tested = worst = 0
    for x, y, records, n in todo:
        for a, b in product(alphabet, repeat=2):
            u, v = x + (a,), y + (b,)
            if marking:
                if max(u.count(3), v.count(3)) > 2:
                    continue
                fee = 5 * int(4 in (a, b))
            else:
                fee = 3 * int(
                    (a == 3 and u.count(3) > 2) or (b == 3 and v.count(3) > 2)
                )
            packed, cover = advance(u, v, records, fee)
            tested += 1
            gain = cover[0, 0, 0]
            assert gain >= -6
            worst = min(gain, worst)
            u, v = suffix(u), suffix(v)
            if u > v:
                u, v = v, u
                packed, cover = flip(packed), flip(cover)
            if any(
                all(key in cover and cover[key] >= w for key, w in old.items())
                for old in seen[u, v]
            ):
                continue
            seen[u, v].append(packed)
            todo.append((u, v, packed, n + 1))
    print("marking", marking, "states", len(todo), "steps", tested,
          "max depth", todo[-1][-1], "worst", worst)
    return todo


if __name__ == "__main__":
    short_proof()
    certify(False)
    certify(True)
