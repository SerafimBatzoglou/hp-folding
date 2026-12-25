"""Compare Lean's simultaneous repair with the sequential Python implementation."""
from pathlib import Path
import itertools
import os
import random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import every


def encode(active, doubles):
    return [0 if i not in active else 1 if i not in doubles else 2 + (i-2 not in active)
            for i in range(16)]


def cases():
    # All separated masks on seven starts opposite one double, including
    # both choices of reserve and every feasible assignment of other doubles.
    for i, cheap in itertools.product((2, 6, 10, 14), (False, True)):
        if i == 2 and not cheap:
            continue
        xs = encode({i} if cheap else {i, i-2}, {i})
        start = 8 if i < 8 else 1
        for mask in range(1 << (15-start if start == 8 else 6)):
            if mask & (mask << 1):
                continue
            active = {start+j for j in range(7) if mask & (1 << j)}
            can = sorted(j for j in active if j % 4 == 2)
            for sub in range(1 << len(can)):
                ys = encode(active, {j for k, j in enumerate(can) if sub & (1 << k)})
                yield xs, ys
                yield ys, xs
    rng = random.Random(398)

    def arm():
        active = set()
        for i in range(1, 15):
            if i != 7 and i-1 not in active and rng.randrange(3):
                active.add(i)
        return encode(active, {i for i in active if i % 4 == 2 and rng.randrange(2)})

    for _ in range(400):
        yield arm(), arm()


def cells(xs):
    return [(i, None if x == 0 else ("tip", range(4), ()) if x == 1
             else ("long", range(20), range(22))) for i, x in enumerate(xs)]


def run():
    inputs = list(cases())
    payload = "".join(" ".join(map(str, x+y))+"\n" for x, y in inputs)
    result = subprocess.run(["lake", "env", "lean", "-j2", "--run", "CheckShift.lean"],
                            cwd=HERE, env={**os.environ, "LEAN_NUM_THREADS": "2"},
                            input=payload, capture_output=True, text=True, check=True)
    lines = result.stdout.splitlines()
    assert len(lines) == len(inputs)
    moved = erased = 0
    for (xs, ys), line in zip(inputs, lines):
        x, y = cells(xs), cells(ys)
        joins, drops = every.resolve(x, y, 2, wide=True, shift=True)
        assert not joins
        want = [0 if not t else {"tip": 1, "long": 2, "moved": 3}[t[0]] for _, t in x+y]
        got = list(map(int, line.split()))
        assert got == want, (xs, ys, want, got)
        moved += got.count(3)
        erased += drops
    assert moved and erased
    print(f"{len(inputs)} paired lists matched, {moved} shifts and {erased} removals")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("the regression requires assertions")
    run()
