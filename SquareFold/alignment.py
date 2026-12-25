"""Maximum certified payment for a circular list of nested rungs.
Same-color H sites must have step distance at least four.
"""


def steps(i, j, a, b, free, hs):
    # Left arm goes clockwise from i to a, right arm backwards from j to b.
    if (i - a) % 2:
        d = abs(i - a) == 1
        e = abs(j - b) == 1
        if d == e or ((d or free & 1) and (e or free & 2)):
            yield (3 if d == e else int(d) + 2 * int(e)), 0, "P"
    else:
        u, v, w, x = (int(t in hs) for t in (i + 1, j - 1, a - 1, b + 1))
        yield 3, u * v + w * x, "L"
        if free == 3:
            yield 0, 1 + w + v, "Z"
            yield 0, 1 + u + x, "z"


def optimize(positions):
    order = sorted(positions)
    hs = set(order)
    n = len(order)
    order = order * 2
    dp = {}
    maximum = (-1, None)
    for span in range(1, n):
        for t in range(n):
            end = t + span
            i, j = order[t], order[end]
            if (i - j) % 2 == 0:
                continue
            # Stopping earns the current rung unless it is covalent.
            for f in (0, 1, 2, 3):
                value = int(abs(i - j) != 1)
                choice = None
                for l in range(t + 1, end - 1):
                    a = order[l]
                    for r in range(l + 1, end):
                        b = order[r]
                        if (a - b) % 2 == 0:
                            continue
                        for g, bonus, k in steps(i, j, a, b, f, hs):
                            sub = (l % n, r - l, g)
                            v = 1 + bonus + dp[sub][0]
                            if v > value:
                                value, choice = v, (k, sub)
                dp[t, span, f] = value, choice
            value = dp[t, span, 3][0]
            if span == n - 1 and abs(i - j) == 1 and span > 1:
                value -= 1
            if value > maximum[0]:
                maximum = value, (t, span, 3)
    val, node = maximum
    pairs = []
    moves = ""
    while node is not None:
        t, span, f = node
        pairs.append((order[t], order[t + span]))
        _, nxt = dp[node]
        if nxt is None:
            break
        k, node = nxt
        moves += k
    return val, moves, pairs
