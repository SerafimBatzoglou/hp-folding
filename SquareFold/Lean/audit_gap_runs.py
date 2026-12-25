"""Check the gap bounds by literal rotations of the manuscript's units.

Use both arm orders on every word of length 14. Reversal permutes this
test set. Compute the prices with the original site labels. The input
word is never compressed when deciding whether a backbone edge exists.
"""
from itertools import product
from audit_cuts import rows, price


def test(a, b, bound=None):
    ring = sorted(a + b)
    assert all(abs(i - j) != 1 for x in a for y in b for i in x for j in y)
    right = len(b)
    scores = []
    for k in range(len(ring)):
        order = ring[k:] + ring[:k]
        if not all(x in a for x in order[:len(a)]):
            continue
        lefts = [x for x in order[:right] if x in a]
        rights = [y for y in reversed(order[right:]) if y in b]
        assert len(lefts) == len(rights) == min(len(a), len(b))
        scores.append(sum(price(x, y) for x, y in zip(lefts, rights)))
    if bound is None:
        bound = 2 * min(sum(map(len, a)), sum(map(len, b)))
    assert max(scores) >= bound
    return int(max(scores) == bound)


def check(word, p):
    xs, ys, gaps = rows(word, p)
    # Greedy centers with the original indices, keeping every other
    # member of each parity cluster starting with its left endpoint.
    centers = set()
    for j in range(p, len(word), 2):
        if word[j] == 'H' and j - 2 not in centers:
            centers.add(j)
    partners = [j for x in centers for j in (x - 1, x + 1)
                if 0 <= j < len(word) and word[j] == 'H']
    occupied = {j for j in range(1 - p, len(word), 2)
                if word[j] == 'H' and any(0 <= i < len(word) and word[i] == 'H'
                                          for i in (j - 1, j + 1))}
    assert len(partners) == len(set(partners)) and set(partners) <= occupied
    counts = [0, 0, 0, 0]
    for key, sites in gaps.items():
        if not sites:
            continue
        keep = set(sites)
        keep.update(i for g in (xs if key in xs else ys) for i in g)
        sub = ''.join('H' if i in keep else 'P' for i in range(len(word)))
        a, b, _ = rows(sub, p)
        counts[0] += 1
        counts[1] += test(a, b)
        # Equalize both sides, taking as many whole doubles as possible.
        n = min(len(a), len(b))
        selected = [sorted(arm, key=len, reverse=True)[:n] for arm in (a, b)]
        chosen = {i for arm in selected for g in arm for i in g}
        reduced = ''.join('H' if i in chosen else 'P' for i in range(len(word)))
        left, right, _ = rows(reduced, p)
        assert sorted(left) == sorted(selected[0])
        assert sorted(right) == sorted(selected[1])
        run, opposite = (ys, xs) if key in xs else (xs, ys)
        e = len(sites)
        x, y = (sum(len(g) - 1 for g in arm) for arm in (run, opposite))
        old = min(e, len(opposite) + y)
        bound = min(len(opposite) + y, e + min(y, max((e + 1) // 2, e - x)))
        assert len(chosen) - n >= bound >= old
        counts[2] += bound > old
        counts[3] += int(bool(test(left, right, 2 * bound)))
    return counts


if __name__ == "__main__":
    assert __debug__
    total = tight = improved = equal = 0
    for mask in product("HP", repeat=14):
        for p in (0, 1):
            n, t, u, v = check(''.join(mask), p)
            total += n
            tight += t
            improved += u
            equal += v
    print(f"{2 * (1 << 14)} ordered center tests")
    print(f"{total} nonempty gap restrictions, {tight} sharp half-contact bounds")
    print(f"priority selection improves {improved} bounds and is sharp on {equal} trials")
