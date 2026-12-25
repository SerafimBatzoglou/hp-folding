"""Compare Lean's table writer with independently numbered field operations."""
from pathlib import Path
from subprocess import check_output
from tower_check import mul, seed, unity


def unary(n):
    return "1"*n + "0"


def expected():
    for k in range(4):
        q = 1 << (1 << k)
        tape = "".join(map(unary, [q, 0, unity(k), seed(k)]))
        rows = []
        for op in [0, 1]:
            for x in range(q):
                row = [mul(k, x, y) if op else x ^ y for y in range(q)]
                if k < 3:
                    tape += "".join(map(unary, row))
                rows.append(f"row {k} {op} {x} " + ",".join(map(str, row)))
        if k < 3:
            yield f"tape {k} {tape}"
        yield from rows


if __name__ == "__main__":
    raw = check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "FieldTableCheck.lean"],
        cwd=Path(__file__).parent, text=True,
    )
    tapes = cells = 0
    for line, want in zip(raw.splitlines(), expected(), strict=True):
        if line != want:
            raise ValueError((line[:100], want[:100]))
        if line.startswith("tape"):
            tapes += 1
        else:
            cells += line.count(",") + 1
    print(tapes, "whole tapes and", cells, "field operation entries")
