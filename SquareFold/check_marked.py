"""Finite induction using unordered pairs of masks, and a separate ordered replay."""

from functools import lru_cache
from itertools import product, combinations_with_replacement

from check_ledger import options
from ledger import transitions
from marked import INC, credit


def close():
    masks = list(combinations_with_replacement(range(4), 2))

    @lru_cache(None)
    def matrix(x, y):
        rows = []
        for f, g in masks:
            row = {}
            for a, k, _ in transitions(x, y, f):
                for b, h, _ in transitions(x, y, g):
                    for j, (u, v) in enumerate(masks):
                        if (a & u == u and b & v == v) or (a & v == v and b & u == u):
                            row[j] = max(row.get(j, -9), k + h - 1)
            rows.append(list(row.items()))
        return rows

    todo = [(0, 0, (0,) * len(masks))]
    known = set(todo)
    steps = 0
    for a, b, v in todo:
        for x, y in product(range(6), repeat=2):
            c, d = max(0, a + INC[x]), max(0, b + INC[y])
            fee = int(c > 2 or d > 2) - credit(x, y)
            u = [-99] * len(masks)
            for z, row in zip(v, matrix(x, y)):
                if z < -1:
                    continue
                for j, value in row:
                    u[j] = max(u[j], z + value + fee)
            assert u[0] >= 0
            state = (min(2, c), min(2, d),
                     tuple(min(1, z) if z >= -1 else -99 for z in u))
            if state not in known:
                todo.append(state)
                known.add(state)
            steps += 1
    print("unordered masks", len(todo), "transitions", steps)


def replay():
    # Use exact outgoing masks and keep the two schedules in a specified order.
    # This implementation imports neither its moves nor its payments from marked.
    rays = list(product((False, True), repeat=2))
    both = ((True, True), (True, True))
    initial = (0, 0, ((*both, 0),))
    moves = {}
    for label in product(range(6), repeat=2):
        for f in rays:
            row = {}
            for g, gain in options(label, f):
                row[g] = max(row.get(g, -1), gain)
            moves[label, f] = tuple(row.items())

    def counter(n, label):
        if not label:
            return n + 1
        if label <= 2:
            return n
        return n - 1 if n else 0

    pays = ((0, 0, 0, 0, 0, 0),
            (0, 2, 0, 2, 0, 0),
            (0, 0, 2, 2, 0, 0),
            (0, 2, 2, 4, 0, 2),
            (0, 0, 0, 0, 0, 0),
            (0, 0, 0, 2, 0, 1))

    todo, seen = [initial], {initial}
    count = 0
    for i, j, entries in todo:
        for pair in product(range(6), repeat=2):
            x, y = pair
            a, b = counter(i, x), counter(j, y)
            price = pays[x][y] + int(max(a, b) <= 2)
            row = {}
            for l, r, z in entries:
                for s, gain in moves[pair, l]:
                    for t, more in moves[pair, r]:
                        val = z + gain + more - price
                        if val >= -2 and val > row.get((s, t), -3):
                            row[s, t] = min(2, val)
            assert max(row.values()) >= 0
            v = tuple(sorted((a, b, z) for (a, b), z in row.items()))
            next_state = min(a, 2), min(b, 2), v
            if next_state not in seen:
                todo.append(next_state)
                seen.add(next_state)
            count += 1
    print("ordered replay", len(todo), "transitions", count)


if __name__ == "__main__":
    close()
    replay()
