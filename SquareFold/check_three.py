"""Replay the three-run boundary and audit the geometric lower bounds."""

from collections import Counter
from random import Random
from subprocess import check_output
from check_universal import direct
from three_runs import balanced, choices, draw_fixed, realize, runs, schedules


def replay():
    lines = check_output([".scratch/three"], text=True).splitlines()
    gaps = []
    goals = []
    for line in lines:
        sizes = list(map(int, line.split()))
        assert len(sizes) == 6 and min(sizes) >= 1
        m = sum(sizes[::2])
        assert m == sum(sizes[1::2])
        gaps.append("".join("0" * (k - 1) + "?" for k in sizes))
        goals.append((6 * m + 13) // 8)
    output = check_output([".scratch/univ", "probe"], input="\n".join(gaps) + "\n", text=True)
    values = list(map(int, output.split()))
    assert len(gaps) == len(values)
    for s, v, g in zip(gaps, values, goals):
        assert direct(s) == v >= g, (s, v, g)
    print("replayed", len(gaps), "slack", Counter(v - g for v, g in zip(values, goals)))
    return [list(map(int, line.split())) for line in lines]


def physical(w, vertices):
    assert len(vertices) == len(w) == len(set(vertices))
    assert all(abs(x - a) + abs(y - b) == 1
               for (x, y), (a, b) in zip(vertices, vertices[1:]))
    h = {p: i for i, (p, c) in enumerate(zip(vertices, w)) if c == "H"}
    return sum(
        j > i + 1
        for (x, y), i in h.items()
        for j in (h.get((x + dx, y + dy), -1) for dx, dy in ((0, 1), (0, -1), (1, 0), (-1, 0)))
    )


def audit(w, stats):
    h = [i for i, c in enumerate(w) if c == "H"]
    blocks = balanced(runs(h))
    assert len(blocks) == 6
    m = sum(map(len, blocks[::2]))
    assert sum(map(len, blocks[1::2])) == m
    N = len(w) + 2 + len(w) % 2
    optimum = 0
    for plan in schedules(blocks):
        t = len(plan)
        # Compute counts directly from full lists, including all gaps between
        # the merged runs. For each lower bound use actual lists of gaps.
        fixed = ordinary = 0
        capcost = 0
        for k, (a, b) in enumerate(plan):
            q = min(len(a), len(b))
            fixed += q
            capcost += max(0, (2 if t == 1 else 1) - abs(len(a) - len(b)))
            x, y = (a[1:], b[1:]) if k else (a, b)
            if not x or not y:
                continue
            ll = [(j - i) % N for i, j in zip(x, x[1:])]
            rr = [(i - j) % N for i, j in zip(y, y[1:])]
            small = min(len(x), len(y))
            units = min(sum(2 + (d > 2) for d in arm) for arm in (ll, rr))
            short = sum(d == e == 2 for d, e in zip(ll, rr))
            ordinary += max(1 + (units + 1) // 2, small + short, small + int(small >= 2))
        fixed += int(fixed > t) - capcost if t <= 2 else -2
        for j, (kind, (v, pairs, steps)) in enumerate(choices(len(w), plan)):
            if j == 0:
                assert v >= fixed
            elif j == 1:
                assert v >= ordinary - 2
            else:
                assert all(abs(i - j) > 1 for i, j in pairs)
            walk = (draw_fixed if kind else realize)(len(w), pairs, steps)
            score = physical(w, walk)
            assert score >= v
            optimum = max(optimum, v)
            stats["drawings"] += 1
        stats["plans"] += 1
    if m >= 208:
        assert 64 * (optimum + 9) >= 51 * m
    stats["words"] += 1


def check():
    data = replay()
    rng = Random(1488)
    for _ in range(140):
        m = rng.randrange(7, 33)
        def split(v):
            i, j = sorted(rng.sample(range(1, v), 2))
            return [i, j - i, v - j]
        data.append([k for p in zip(split(m), split(m + rng.randrange(7))) for k in p])
    data.extend(([157, 94, 25, 20, 26, 94], [70, 207, 70, 1, 70, 2]))
    stats = Counter()
    for sizes in data:
        w = []
        for k in sizes:
            w.extend("H" + "P" * rng.choice([1, 1, 1, 3, 5, 11]) for _ in range(k - 1))
            w.extend(["H", "P" * rng.choice([0, 0, 2, 4])])
        audit("".join(w), stats)
    print(stats)


if __name__ == "__main__":
    check()
