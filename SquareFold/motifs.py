"""Exact ordered two-arm test. One arm has four steps per H, the other two.
Enumerate nonnegative-prefix sequences of four allowed path components.
The geometry here relaxes the problem by permitting additional contacts.
"""

from collections import Counter

# For each A rank list all required neighboring B ranks.
SHAPES = {
    "P": [(0,), (0, 1), (1,)],
    "N": [(0, 1)],
    "X": [(0,), (0, 1)],
    "Y": [(0, 1), (1,)],
}


def near(z):
    return (z + 1, z - 1, z + 1j, z - 1j)


def walks(start, steps, forbidden, requirements):
    v = [start]

    def go():
        i = len(v)
        if i > steps:
            yield tuple(v)
            return
        for p in near(v[-1]):
            if p in v or p in forbidden:
                continue
            if i in requirements and p not in requirements[i]:
                continue
            v.append(p)
            yield from go()
            v.pop()

    return go()


def pieces(continuing):
    # The first contact of the component is anchored at (0,1).
    # When continuing, include paths up to the first pair of the next
    # component, requiring adjacency but leaving its orientation unrestricted.
    for name, shape in SHAPES.items():
        pattern = shape + [(2,)] if continuing else shape
        for b in walks(1, 2 + 2 * continuing, {0}, {}):
            constraints = {
                4 * i: set.intersection(*(set(near(b[2 * j])) for j in js))
                for i, js in enumerate(pattern)
            }
            if 0 not in constraints[0]:
                continue
            for a in walks(0, 4 * (len(pattern) - 1), set(b), constraints):
                yield name, a, b


def search():
    terminal = list(pieces(False))
    continued = list(pieces(True))
    assert (len(terminal), len(continued)) == (22, 84)
    results = Counter()

    def visit(root, direction, past, balance, size):
        # The two current starts are not in past. Each completed arm
        # has all its earlier sites in past, including its P sites.
        for more, choices in [(False, terminal), (True, continued)]:
            for name, a, b in choices:
                total = balance + len(SHAPES[name]) - 2
                if total < 0:
                    continue
                if any(root + z * direction in past for z in a + b):
                    continue
                if more:
                    used = past | {root + z * direction for z in a[:-1] + b[:-1]}
                    visit(
                        root + a[-1] * direction,
                        (b[-1] - a[-1]) * direction,
                        used,
                        total,
                        size + 1,
                    )
                else:
                    results[size + 1, total] += 1

    visit(0, 1, set(), 0, 0)
    return results


if __name__ == "__main__":
    hist = search()
    print(sorted(hist.items()))
    assert set(hist) == {(n, w) for w in range(2) for n in range(1, 7 - w)}
    assert max(n + 7 * w for n, w in hist) == 12
