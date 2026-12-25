"""Audit the Lean tipped drawing, including the spare first level.

Build a second path from the original Python primitives. Verify the
specified 2h contacts individually on the Lean output. Compare the old
tipped implementation separately since its choice of path can differ.
"""
from collections import Counter
from itertools import product, accumulate
import os
import random
import subprocess

from check_spans import HERE, audit, mixed


def cases():
    rng = random.Random(398)
    for h, start, gap, exit_gap in product(range(1, 32), (2, 4, 8), (1, 5), (1, 3, 5, 11)):
        def even():
            return 2 if gap == 1 else 2*rng.randint(1, 4)
        u = list(accumulate((even() for _ in range(h-1)), initial=start))
        v = list(accumulate((even() for _ in range(h+1)), initial=u[-1]+gap))
        yield v[-1]+exit_gap, u, v
    # Independently vary the two tip spacings, including one real primary.
    for h, start, gap, slack, turn in product((1, 2, 6), (2, 4), (1, 3), (2, 4, 14), (2, 4, 10)):
        u = [start+4*i for i in range(h)]
        a = u[-1]+gap
        v = [a, a+slack] + [a+slack+turn+2*i for i in range(h)]
        yield v[-1]+3, u, v


def oracle(d, u, v):
    if v[-1] == d-1:
        return "corner", list(mixed.single(0, d, u, v[1:-1], False))
    if u[0] >= 4:
        return "spare", list(mixed.single(0, d, [2, *u], v[1:], False))
    raised = [(x, y, -z) for x, y, z in mixed.extra_arm(u, v[1:])]
    ground = [(x, y, 0) for x, y in mixed.hook((d-3-v[-1])//2)]
    return "bend", raised + ground + [(1, 1, 0)]


def check(case, line):
    d, u, v = case
    h = len(u)
    vals = list(map(int, line.split()))
    assert len(vals) == 3*(d+1)
    pts = list(zip(*(iter(vals),)*3))
    name, expected = oracle(*case)
    assert pts == expected, (case, next(j for j in range(d+1) if pts[j] != expected[j]))
    audit(pts, u, v, d, 2*h, False)
    old = list(mixed.tipped(0, d, u, v, False))
    audit(old, u, v, d, 2*h, False)
    if name == "spare":
        # Both neighbors of every genuine outward anchor are paid.
        edges = [(t, w) for i, t in enumerate(u) for w in (v[-1-i], v[-2-i])]
        assert 2 not in u and 2 not in v
    else:
        back = list(reversed(v[1:-1] if name == "corner" else v[2:]))
        edges = list(zip(u, back, strict=True)) + list(zip(u[1:], back[:-1], strict=True))
        edges.append((0, d-1) if name == "corner" else (u[-1], v[1]))
    assert len(set(edges)) == 2*h
    H = {0, *u, *v}
    for i, j in edges:
        assert i in H and j in H and i+1 < j
        assert sum(abs(a-b) for a, b in zip(pts[i], pts[j])) == 1
    return name, pts != old


def run():
    tests = list(cases())
    data = "".join(" ".join(map(str, (d, len(u), *u, *v)))+"\n" for d, u, v in tests)
    result = subprocess.run(["lake", "env", "lean", "-j2", "--run", "CheckTip.lean"],
                            cwd=HERE, env={**os.environ, "LEAN_NUM_THREADS": "2"},
                            input=data, text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stdout[-500:]+result.stderr[-500:])
    results = [check(c, l) for c, l in zip(tests, result.stdout.splitlines(), strict=True)]
    print(f"{len(results)} paths, {sum(d+1 for d, _, _ in tests)} sites, "
          f"{sum(2*len(u) for _, u, _ in tests)} named contacts, "
          f"{sum(changed for _, changed in results)} paths differ from original tipped, "
          f"{dict(Counter(k for k, _ in results))}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("the regression requires assertions")
    run()
