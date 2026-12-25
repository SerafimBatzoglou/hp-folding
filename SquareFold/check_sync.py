"""Exact finite induction for two lists of gaps at clocks one and two."""

from collections import Counter
from check_arm_weights import moves


def step(state, letter, start):
    # Symbols are 2 for short, 3 for long, with time one less.
    x, y, d, records = state
    left = d <= 0
    if left:
        x += (letter,)
        d += letter - 1
    else:
        y += (letter,)
        d -= letter - 1
    scores = {
        (i + left, j + (not left), f): value - 2 for i, j, f, value in records
    }
    for i in range(len(x), 0, -1):
        for j in range(len(y), 0, -1):
            for f in range(4):
                if (i, j, f) not in scores:
                    continue
                for a, b, g, twice in moves(x[-i:], y[-j:], f):
                    u, v = i - a, j - b
                    gain = scores[i, j, f] + 3 * (twice // 2)
                    # Difference of the two consumed times.
                    dx = sum(x[len(x) - u :]) - u
                    dy = sum(y[len(y) - v :]) - v
                    if gain + 2 * (u + v) >= (
                        2 * abs(d - dx + dy) + 2 * int(g != 3) - 2 * int(start != 3)
                    ):
                        return None
                    key = u, v, g
                    scores[key] = max(gain, scores.get(key, gain))

    assert max(scores.values()) >= -2 * abs(d) - 2 * int(start != 3)
    kept = tuple(
        sorted(
            (i, j, f, w)
            for (i, j, f), w in scores.items()
            if i <= 2 and j <= 2 and w >= -14
        )
    )
    assert kept
    return x[-2:], y[-2:], d, kept


def certify(start):
    root = ((), (), 0, ((0, 0, start, 0),))
    todo = [root]
    seen = {root: 0}
    count = Counter()
    for state in todo:
        for w in (2, 3):
            nxt = step(state, w, start)
            if nxt is None:
                count["induction"] += 1
            else:
                count["continuations"] += 1
                if nxt not in seen:
                    seen[nxt] = seen[state] + 1
                    todo.append(nxt)
    print("start", start, "states", len(seen), "max depth", max(seen.values()), count)


if __name__ == "__main__":
    certify(0)
    certify(3)
