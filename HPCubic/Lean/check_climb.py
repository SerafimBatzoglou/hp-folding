"""Compare the Lean ascending pairs directly with RAISED and MIXED.

Score just the witnesses. In a coupled request mark the bend but leave
the artificial anchor itself polar. Check the claimed pairs individually.
"""
from itertools import product, accumulate
import os
import random
import subprocess

from check_spans import HERE, audit, mixed


def cases():
    rng = random.Random(398)
    for bend in (False, True):
        heights = [1, 2, 3] if bend else [1, 2, 3, 4, 7, 16, 30, 31]
        for h, gap, exit_gap, stretch in product(
                heights, (1, 3, 5, 7, 9, 13, 35), (1, 3, 5, 17), (1, 5)):
            def even():
                return 2 * rng.randint(1, stretch)
            x = 1 + even() if bend else 0
            start = x + 1 + even() if bend else even()
            u = list(accumulate((even() for _ in range(h-1)), initial=start))
            v = list(accumulate((even() for _ in range(h+int(bend))), initial=u[-1]+gap))
            yield v[-1]+exit_gap, x, u, v


def check(case, line):
    d, x, u, v = case
    levels = [x-1, *u] if x else u
    used = v[:-1] if d-v[-1] == 1 else v[1:]
    values = list(map(int, line.split()))
    assert len(values) == 3*(d+1)
    pts = list(zip(*(iter(values),)*3))
    original = list(mixed.single(0, d, levels, used, False))
    assert pts == original, (case, next(i for i in range(d+1) if pts[i] != original[i]))
    goal = 2*len(levels)-1
    audit(pts, u, [x, *v] if x else v, d, goal, False)
    # Alternate vertical and cross links. Replace the first if necessary.
    edges = [(t, w) for t, w in zip(levels, reversed(used), strict=True)]
    edges += list(zip(levels[1:], reversed(used[1:]), strict=True))
    if x:
        edges[0] = x, u[0]
    short = used[0] == u[-1]+1
    if d-v[-1] == 1:
        edges.remove((u[-1], used[0]))
        edges.append((0, d-1))
    H = {0, x, *u, *v}
    assert len(set(edges)) == len(edges) == goal
    for a, b in edges:
        assert a in H and b in H and a+1 < b
        assert sum(abs(i-j) for i, j in zip(pts[a], pts[b])) == 1
    return short


def run():
    tests = list(cases())
    data = "".join(" ".join(map(str, (d, x, len(u), *u, *v)))+"\n" for d, x, u, v in tests)
    result = subprocess.run(["lake", "env", "lean", "-j2", "--run", "CheckClimb.lean"],
                            cwd=HERE, env={**os.environ, "LEAN_NUM_THREADS": "2"},
                            input=data, text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stdout[-500:]+result.stderr[-500:])
    short = sum(check(case, line) for case, line in zip(tests, result.stdout.splitlines(), strict=True))
    print(f"{len(tests)} paths, {sum(t[0]+1 for t in tests)} sites, "
          f"{sum(bool(t[1]) for t in tests)} artificial anchors, {short} covalent tips")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("the regression requires assertions")
    run()
