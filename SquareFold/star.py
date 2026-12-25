"""Two- and three-contact certificates with no additive loss, including endpoints."""

from strip import path


def fan(n, i, j, k, center):
    # Positions in input order. Anchor the first H at (0,0).
    if center == k:
        return fan(n, n - 1 - k, n - 1 - j, n - 1 - i, n - 1 - k)[::-1]
    a = (j - i - 1) // 2
    assert a >= 1 and j - i == 2 * a + 1
    left = [(u, 0) for u in range(-i, 1)]
    mid = path((0, 0), (0, -a), (1, -a), (1, 0))
    b = (k - j) // 2
    x = int(center == j)
    assert b >= 1 and k - j == 2 * b + x
    right = path((1, 0), (b + x, 0), (b + x, 1), (x, 1))
    return left + mid + right + [(x, u) for u in range(2, n + 1 - k)]


def endpoint(n, j, k, l):
    """Contact three eligible H's with the initial H."""
    a, b, c = (j - 1) // 2, (k - j) // 2, (l - k) // 2
    return [(0, 0)] + path(
        (0, 0),
        (0, -a),
        (1, -a),
        (1, 0),
        (b, 0),
        (b, 1),
        (0, 1),
        (0, c),
        (-1, c),
        (-1, 0),
        (-(n - l), 0),
    )


def star(word):
    for rev in [1, -1]:
        v = word[::rev]
        if v.startswith("H"):
            hits = [j for j in range(3, len(v), 2) if v[j] == "H"]
            if len(hits) >= 3:
                return endpoint(len(v), *hits[:3])[::rev]

    hs = [i for i, c in enumerate(word) if c == "H"]
    for i in hs:
        ends = [j for j in hs if abs(i - j) >= 3 and (i - j) % 2]
        if len(ends) >= 2:
            return fan(len(word), *sorted([i, *ends[:2]]), i)
    for i in hs:
        for j in hs:
            if j - i >= 3 and (j - i) % 2:
                a = (j - i - 1) // 2
                return [(-i, 0)] + path(
                    (-i, 0), (0, 0), (0, a), (1, a), (1, 0), (1, 1 + j - len(word))
                )
    return [(i, 0) for i in range(len(word))]
