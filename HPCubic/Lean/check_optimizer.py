"""Run the Lean optimizer against the original signed SHIFT_WINDOW menu."""
from pathlib import Path
import os
import random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import every


def inputs():
    # Include legal piece shapes and synthetic inputs exercising rare choices.
    rows = [
        (), (0,), (1,), (0, 3), (0, 0, 3), (-1, 0, 2), (0, 0, 0, 5),
        (0, 0, 0, 0, 6), (0, 0, 0, 0, 0, 7), (0, 3, 3), (0, 3, 4),
        (0, -3, 4), (0, 4, 5), (0, 3, 6, 6), (0, -3, 6, 6), (0, 6, 6, 3),
        (0, 6, 6, 3, 1), (0, 6, 6, -3, 1), (0, 7, 0, 7),
        (-1, 1, 1, 1, 4, 0, 0, 3), (0,)*12+(12,), (0,)*16+(18,)
    ]
    rng = random.Random(398)
    for _ in range(20):
        n = rng.randrange(3, 8)
        rows.append(tuple(rng.choice([0, 0, -1, 2, 3, -3, -4, 6, 7])
                          for _ in range(n-1)) + (rng.randrange(1, 9),))
    for row in rows:
        for phase in range(4):
            yield phase, row


def run():
    cases = list(inputs())
    payload = "".join(" ".join(map(str, (s, *r)))+"\n" for s, r in cases)
    result = subprocess.run(["lake", "env", "lean", "-j2", "--run", "CheckOptimizer.lean"],
                            cwd=HERE, env={**os.environ, "LEAN_NUM_THREADS": "2"},
                            input=payload, capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(result.stdout[-500:]+result.stderr[-500:])
    lines = result.stdout.splitlines()
    assert len(lines) == len(cases)
    for (s, r), line in zip(cases, lines):
        expected = every.optimize(r, s, coupled=True, wide=True, sharp="shift")
        actual = tuple(map(int, line.split()))
        assert actual == expected, (s, r, expected, actual)
    print(f"{len(cases)} signed optimizer comparisons matched payment and marker count")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("the regression requires assertions")
    run()
