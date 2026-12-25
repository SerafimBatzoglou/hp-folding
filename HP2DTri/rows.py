"""Two explicit folds on Z^2 with steps ±(1,0), ±(0,1), ±(1,1)."""


def ends(word):
    if set(word) - {"H", "P"}:
        raise ValueError("Expected only H and P")
    h = [i for i, x in enumerate(word) if x == "H"]
    if not h:
        return len(word), [], 0
    return h[0], [b - a - 1 for a, b in zip(h, h[1:])], len(word) - h[-1] - 1


def partners(gaps):
    """A long gap can use the outer cell of one neighboring zero gap."""
    use = {}
    for i, (a, b) in enumerate(zip(gaps, gaps[1:])):
        if i in use:
            continue
        if (a == 0 and b >= 2) or (b == 0 and a >= 2):
            use[i], use[i + 1] = i + 1, i
    return use


def bounds(word):
    """Return two guaranteed scores and a universal upper bound."""
    if "H" not in word:
        return 0, 0, 0
    _, gaps, _ = ends(word)
    h = len(gaps) + 1
    g = sum(n > 0 for n in gaps)
    unmatched = sum(n >= 2 for n in gaps) - len(partners(gaps)) // 2
    transitions = sum(a != b for a, b in zip(word, word[1:]))
    centers = sum(a == c != b for a, b, c in zip(word, word[1:], word[2:]))
    tips = int(word[0] == "H") + int(word[-1] == "H")
    upper = (4 * h + tips - transitions + centers) // 2
    return max(0, h + g - 2 * unmatched - 2), g + int(h >= 3) + int(h >= 4), upper


def outward(x, n, down=True):
    """Two columns of P's in the indicated half-plane."""
    k = (n + down) // 2
    d = -1 if down else 1
    return [(x, d * i) for i in range(1, k + 1)] + [
        (x + 1, d * i) for i in range(n - k, 0, -1)
    ]


def hairpin(word):
    head, gaps, tail = ends(word)
    if not gaps:
        return [(i, 0) for i in range(len(word))]
    match = partners(gaps)
    rank = [0]
    for i, n in enumerate(gaps):
        rank.append(rank[-1] + 1 + (n >= 2 and i not in match))
    size = rank[-1] + 1
    turn = max(i for i, t in enumerate(rank) if t < size // 2)
    path = [(i, 0) for i in range(-head, 1)]
    for i, n in enumerate(gaps):
        if i == turn:
            u, v = rank[i], size - 1 - rank[i + 1]
            a = (n + v - u) // 2
            path.extend((u + k, 0) for k in range(1, a + 1))
            path.extend((v + k, 1) for k in range(n - a, -1, -1))
            continue
        upper = i > turn
        x = rank[i] - (size - 1 if upper else 0)
        t = x - (match.get(i) == i - 1 and n >= 2)
        # A single P has to occupy the triangular tip of its own gap.
        sites = outward(t, n) + [(x + rank[i + 1] - rank[i], 0)]
        path.extend([(-a, 1 - b) for a, b in sites] if upper else sites)
    path.extend((-i, 1) for i in range(1, tail + 1))
    return path


def triangle(word):
    head, gaps, tail = ends(word)
    if len(gaps) < 2:
        if not gaps:
            return hairpin(word)
        # Two H sites can always be made adjacent.
        return (
            [(i, 0) for i in range(-head, 1)]
            + outward(0, gaps[0])
            + [(i, 0) for i in range(1, tail + 2)]
        )
    path = [(0, i) for i in range(head, -1, -1)]
    n, m = gaps[:2]
    path.extend((-i, 0) for i in range(1, n // 2 + 1))
    path.extend((-i, -1) for i in range(n - n // 2, -1, -1))
    path.extend((0, -1 - i) for i in range(1, m // 2 + 1))
    path.extend((1, -i) for i in range(m - m // 2, -1, -1))
    for i, n in enumerate(gaps[2:], 1):
        path.extend(outward(i, n, down=(i % 2 == 0)))
        path.append((i + 1, 0))
    path.extend((len(gaps) + i, 0) for i in range(tail))
    return path


def score(w, path):
    """Count edges against earlier H sites, excluding chain pairs."""
    seen = set()
    total = 0
    steps = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)]
    for i, (x, y) in enumerate(path):
        if w[i] == "H":
            total += sum((x + a, y + b) in seen for a, b in steps)
            if i and w[i - 1] == "H":
                total -= 1
            seen.add((x, y))
    return total


def diamond(word):
    """Walk three sides of a rhombus, then alternate gaps up a column."""
    head, gaps, tail = ends(word)
    if len(gaps) < 3:
        return triangle(word)
    n, m, k = gaps[:3]
    path = [(i, 1) for i in range(-head, 1)]
    # Use the two leftward rays below the prefix.
    if n == 1:
        path.append((-1, 0))
    elif n >= 2:
        path.extend((-i, 0) for i in range(1, n // 2 + 1))
        path.extend((-i, -1) for i in range(n - n // 2, 0, -1))
    path.append((0, 0))
    path.extend(outward(0, m))
    path.append((1, 0))
    path.extend((1 + b, a) for a, b in outward(0, k, False))
    path.append((1, 1))
    for y, n in enumerate(gaps[3:], 1):
        left = y % 2 == 0
        t = y if left or n < 2 else y + 1
        path.extend((1 + b, a) for a, b in outward(t, n, left))
        path.append((1, y + 1))
    path.extend((1, len(gaps) - 1 + i) for i in range(tail))
    return path


def solve(w):
    candidates = (f(w) for f in (hairpin, diamond))
    reverse = (f(w[::-1])[::-1] for f in (hairpin, diamond))
    return max((*candidates, *reverse), key=lambda p: score(w, p))
