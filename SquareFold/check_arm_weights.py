"""Finite induction for two arbitrary lists of even advances.

Everything is integral. There is no bound on the original number of gaps.
"""

from collections import Counter


def moves(x, y, f):
    """Number consumed left, right, new free rays, and twice the gain."""
    a, b = x[0] == 2, y[0] == 2
    yield 1, 1, (f | int(a) | 2 * int(b)) if a or b else 3, 2
    if f & 2 and (a or f & 1):
        yield 1, 1, 2 * int(b), 4
    if f & 1 and (b or f & 2):
        yield 1, 1, int(a), 4
    if not a and len(y) >= 2 and (b or f & 2):
        yield 1, 2, 2 * int(y[1] == 2), 4
    if not b and len(x) >= 2 and (a or f & 1):
        yield 2, 1, int(x[1] == 2), 4


def step(state, letter):
    x, y, delta, records = state
    left = delta <= 0
    increase = min(abs(delta), letter)
    if left:
        x += (letter,)
        delta += letter
    else:
        y += (letter,)
        delta -= letter
    scores = {
        (i + left, j + (not left), f): v - increase for i, j, f, v in records
    }

    # Closing over moves in decreasing order of the two pending lengths.
    for i in range(len(x), 0, -1):
        for j in range(len(y), 0, -1):
            for f in range(4):
                if (i, j, f) not in scores:
                    continue
                for a, b, g, reward in moves(x[-i:], y[-j:], f):
                    u, v = i - a, j - b
                    value = scores[i, j, f] + reward
                    # The maximum consumed weight minus the smaller read weight.
                    need = max(
                        max(0, delta) - sum(x[len(x) - u :]),
                        max(0, -delta) - sum(y[len(y) - v :]),
                    )
                    if value >= need - int(g == 3):
                        return None  # Nonempty prefix permits induction.
                    key = u, v, g
                    scores[key] = max(value, scores.get(key, value))

    # If the shorter read side is exhausted, a drawing can stop now.
    assert max(scores.values()) >= -1
    kept = tuple(
        sorted(
            (i, j, f, w)
            for (i, j, f), w in scores.items()
            if i <= 2 and j <= 2 and w >= -10
        )
    )
    assert kept
    return x[-2:], y[-2:], delta, kept


def certify():
    # It suffices to start with no rays. For a clear start use a Z first.
    root = ((), (), 0, ((0, 0, 0, 0),))
    todo = [root]
    seen = {root: 0}
    count = Counter()
    for state in todo:
        for w in (2, 3):
            nxt = step(state, w)
            if nxt is None:
                count["induction"] += 1
            else:
                count["continuations"] += 1
                if nxt not in seen:
                    seen[nxt] = seen[state] + 1
                    todo.append(nxt)
    print("states", len(seen), "max discovery depth", max(seen.values()), count)


if __name__ == "__main__":
    certify()
