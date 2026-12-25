"""Reconstruct the two interior domains from the inequalities in the proof.
Read the names and integer arguments of the segments, ignoring their proofs.
"""

import re
from pathlib import Path


def check(stem, side, test, m, n, l, w):
    t = 2 * w - 1
    data = Path("SquareFold", stem + "Cells.lean").read_text()
    args = re.findall(
        r"Sparse\.band \(" + test + r" (\d+)\) l r ((?:\d+ ){5}\d+) = true", data
    )
    got = [tuple(map(int, row.split())) for u, row in args if int(u) == w]
    need = []
    for a in range(n + 1):
        for b in range(l + 1):
            if 2 * b < l or 2 * a < n or b >= a or b >= w:
                continue
            # Compare integers directly, before any quotient or rounding.
            j = n * l + 2 * m + 2 * b * a - t * (a + b)
            v = 2 * a * (l + 2 * b - t) - 4 * b * b
            if 12 * j <= 529 and v <= 4 * l:
                need.append((m, n, l, t, b, a))
    assert sorted(need) == sorted(got) and len(args) == len(got)
    steps = []
    for file in Path("SquareFold").glob(stem + side + "[0-9]*.lean"):
        head = re.search(
            r"theorem "
            + side
            + r"(\d+) : Direct\.segment \("
            + test
            + r" (\d+)\) ((?:\d+ ){5}\d+) :=",
            file.read_text(),
        )
        assert int(head[2]) == w
        *fixed, start, end = map(int, head[3].split())
        assert fixed == [m, n, l, w] and end == int(head[1]) and start <= end
        steps.extend(range(start, end + 1))
    assert sorted(steps) == list(range(65))
    print(stem, len(need), "unit inventories,", len(steps), "mark counts")


if __name__ == "__main__":
    assert __debug__
    check("Mixed64", "R", "mixCut", 31, 32, 31, 23)
    if Path("SquareFold/Final61.lean").exists():
        check("Final61", "L", "finalCut", 30, 30, 30, 22)
    for budget in range(61, 901):
        target = (69 * budget + 199) // 200
        first = min(i for i in range(1, budget + 1) if 200 * (target - 1) < 69 * i)
        request = first + (first in (61, 67) and budget > first)
        assert (request == 64) == (64 <= budget <= 66)
        assert (request == 61) == (budget == 61)
    print("840 budgets checked")
