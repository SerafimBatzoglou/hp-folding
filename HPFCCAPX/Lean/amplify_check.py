"""Independent small examples for the normalization and amplification machines."""
from pathlib import Path
import subprocess


def step(x, tag):
    d, flags = divmod(tag, 16)
    if flags < 8:
        return x, tag
    if flags & 2:
        delta, shift = 1, 1
    elif flags & 1:
        delta, shift = 2, 2
    else:
        delta, shift = 3, 1
    sign = 1 if flags & 4 else -1
    return (x + sign * delta) % 5, 16 * ((d + sign * shift) % 3) + (flags ^ 4)


def unary(i):
    return "1" * i + "0"


def expected():
    for m in [0, 1, 2, 4, 5]:
        for n in [0, 1, 2, 3, 6]:
            swap = [j for i in range(m) for j in (2 * i + 1, 2 * i)]
            if n:
                swap += list(range(2 * m, 2 * m + n * (m // n + 1)))
            for j, k in enumerate(swap):
                yield "swap", m, n, j, k, k
    for i in range(48):
        for x in range(5):
            y, back = step(x, i)
            if step(y, back) != (x, i):
                raise ValueError("not an involution")
            yield "edge", x, i, y, back
        for n in [0, 1, 2, 5, 10]:
            x, log = i % 5, 0
            for j in range(n):
                x, back = step(x, (i + 13*j + j*j) % 48)
                log += back * 48**j
            yield "trip", i, n, x, log
    for a in ["", "1", "00", "010", "1101"]:
        for n in [0, 1, 2, 4, 7]:
            rows = "".join((unary(i) + a)[::-1] + "0" for i in range(n))
            yield "rows", "b" + a, n, "b" + unary(n) + unary(len(a)) + a + rows
            for cap in [0, 1, 2, 3, 5, 11, 23]:
                state = a
                for _ in range(n):
                    state = ("1" + 2 * state)[:cap]
                yield "cap", "b" + a, n, cap, "b" + state


if __name__ == "__main__":
    raw = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "AmplifyCheck.lean"],
        cwd=Path(__file__).parent, text=True,
    )
    rows = raw.splitlines()
    counts = {}
    for line, row in zip(rows, expected(), strict=True):
        if line != " ".join(map(str, row)):
            raise ValueError((line, row))
        counts[row[0]] = counts.get(row[0], 0) + 1
    print(f"Verified {len(rows)} results {counts}")
