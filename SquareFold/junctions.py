"""Averaging near color changes for arbitrary run sizes on a token circle."""

from reflect_runs import runs


def bonus(pairs):
    """pairs lists the positive lengths (X_i, Y_i) in cyclic order."""
    return sum(
        min(x, pairs[j - 1][1]) * min(y, u)
        for x, y in pairs
        for j, (u, _) in enumerate(pairs)
    )


def bound(pairs):
    if not pairs:
        return 0
    x, y = map(sum, zip(*pairs))
    d = 2 * (x + y)
    return (2 * x * y + bonus(pairs) + d - 1) // d


def weighted_runs(word, selected=None):
    if selected is None:
        selected = [
            i for i, c in enumerate(word) if c == "H" and (not i or word[i - 1] != "H")
        ]
    assert all(0 <= i < len(word) and word[i] == "H" for i in selected)
    assert all(i + 1 < j for i, j in zip(selected, selected[1:]))
    hs = set(selected)
    values = [sum(3 - ((i - 2) in hs) for i in part) for part in runs(selected)]
    return list(zip(values[::2], values[1::2]))


def guaranteed(word, selected=None):
    """A lower bound on sublist.plan via the weights of this selection."""
    pairs = weighted_runs(word, selected)
    return max(0, (bound(pairs) - len(pairs) + 1) // 2)
