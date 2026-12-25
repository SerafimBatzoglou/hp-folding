"""Independently enumerate small rotations, compare Lean's bit-level probes."""
from pathlib import Path
import subprocess


def expected():
    for j, v in enumerate([1, 3, 1, 2, 2]):
        yield "field", j, v
    for j in [0, 3, 254, 255]:
        yield "test", j, int(j % 7 < 3)
    for j in [0, 1, 14, 15]:
        yield "read", j, int(j % 5 == 0)
    yield "address", 1
    owners = [v for e in [(2, 2), (1, 1), (1, 2), (3, 1)] for v in e]
    for i, v in enumerate(owners):
        group = [j for j, w in enumerate(owners) if v == w]
        k = group.index(i)
        yield "copy", i, v, k, len(group), group[k]
    for x in [0, 1, 62, 103, 255]:
        for d in [0, 3, 10, 15]:
            p, r = divmod(d, 4)
            # The seed adds (23,1). Each old rotation advances its port by 3.
            a, b = divmod((x + 23) % 256, 16)
            y = 16 * ((a + 3) % 16) + (b + 3) % 16
            yield "grow", x, d, (y + 23) % 256, 4 * ((p + 1) % 4) + (r + 1) % 4
    for m in range(1, 9):
        for n in range(1, m + 1):
            # Place the m old vertices cyclically in n columns, with a spare row.
            slots = [(i % n, 3 * (i // n) + j) for i in range(m) for j in range(3)]
            out = {slots[3 * i + j]: slots[3 * ((i + 2*j + 1) % m) + (j + 1) % 3]
                   for i in range(m) for j in range(3)}
            for x in range(n):
                for d in range(3 * ((m + n - 1) // n + 1)):
                    yield "pad", n, m, x, d, *out.get((x, d), (x, d))


if __name__ == "__main__":
    raw = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "RotationCheck.lean"],
        cwd=Path(__file__).parent, text=True,
    )
    rows = raw.splitlines()
    for line, row in zip(rows, expected(), strict=True):
        if line != " ".join(map(str, row)):
            raise ValueError((line, row))
    print(f"Passed {len(rows)} comparisons including {sum(s.startswith('pad ') for s in rows)} padded slots.")
