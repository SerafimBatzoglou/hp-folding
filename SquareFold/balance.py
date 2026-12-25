"""From a token circle to two shorter circles by parenthesis matching."""


def slots(w, reverse=False):
    """One slot per X. An unmarked slot contains one X, a marked slot ends in Y."""
    assert set(w) <= set("XY") and w.count("X") >= w.count("Y")
    indices = list(range(len(w)))
    if reverse:
        indices.reverse()
    height = minimum = cut = 0
    for j, i in enumerate(indices):
        height += 1 if w[i] == "X" else -1
        if height < minimum:
            minimum = height
            cut = j + 1
    indices = indices[cut:] + indices[:cut]
    stack = []
    for i in indices:
        if w[i] == "X":
            stack.append(i)
        else:
            stack.pop()
    singles = set(stack)
    row = []
    pending = []
    for i in indices:
        if i in singles:
            assert not pending
            row.append((i,))
        else:
            pending.append(i)
            if w[i] == "Y":
                row.append(tuple(pending))
                pending = []
    assert not pending and len(row) == w.count("X")
    return row


def mask(w, row):
    return [int(w[part[-1]] == "Y") for part in row]


def stats(w):
    """The analytic lower bound, including coincidences at the ends of runs."""
    a, b = w.count("X"), w.count("Y")
    if not b:
        return 0
    r = 1
    for back in (False, True):
        p = mask(w, slots(w, back))
        r *= sum(x and not p[(i + 1) % a] for i, x in enumerate(p))
    return (2 * a * b - b * b + r + 2 * a - 1) // (2 * a)


def overlap(w, left, right):
    """Rows are already aligned. Keep all promised pairs in cyclic order."""
    n = len(left)
    p, q = mask(w, left), mask(w, right)
    first = next((j for j in range(n) if not (p[j] and q[j])), 0)
    both = lambda t: p[t % n] and q[t % n]
    out = []
    t = first
    while t < first + n:
        i = t % n
        if not both(t):
            if p[i] != q[i]:
                out.append((left[i][-1], right[i][-1]))
            t += 1
            continue
        start = t
        while t < first + n and both(t):
            t += 1
        # At least one marked run begins at start. It supplies the X's.
        flip = p[i - 1] == 1 and t - start < n
        provider, partner = (right, left) if flip else (left, right)
        xs = [x for j in range(start, t) for x in provider[j % n] if w[x] == "X"]
        assert len(xs) >= t - start
        chosen = list(zip(xs, [partner[j % n][-1] for j in range(start, t)]))
        if not p[t % n] and not q[t % n]:
            chosen.append((provider[(t - 1) % n][-1], partner[t % n][0]))
        out.extend((b, a) if flip else (a, b) for a, b in chosen)
    return out


def halve(w, cyclic):
    """Cut between tokens, keep the larger direction of the resulting alignment."""
    n = len(w)
    for cut in range(n):
        ordered = sorted(((i - cut) % n, (j - cut) % n) for i, j in cyclic)
        if any(y <= b for (_, y), (_, b) in zip(ordered, ordered[1:])):
            continue
        a = [(i, j) for i, j in ordered if i < j]
        b = [(j, i) for i, j in ordered[::-1] if j < i]
        return [((i + cut) % n, (j + cut) % n) for i, j in max((a, b), key=len)]
    raise AssertionError("no decreasing cut")


def witness(w):
    if not w:
        return []
    left, right = slots(w), slots(w, True)
    aligned = max(
        (overlap(w, left, right[i:] + right[:i]) for i in range(len(right))), key=len
    )
    pairs = halve(w, aligned)
    assert len(pairs) >= stats(w)
    return pairs
