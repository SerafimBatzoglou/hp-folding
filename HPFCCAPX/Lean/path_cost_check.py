"""Use direct integer capacities and independent port arithmetic on small scales."""
from collections import Counter
from pathlib import Path
import subprocess


def expected():
    for r in (2, 3, 4, 7):
        for b in (0, 1, 15, 16, 17, 80, 81, 82, 255, 256, 257, 2401, 4095, 4096, 4097):
            for j in (0, 1, 2):
                n = 2**b + j - 1
                level, rate = 1, r*r
                while n > (1 << rate**4):
                    rate *= rate
                    level += 1
                yield "height", r, b, j, level
    for i in range(256*16):
        first, last = divmod(i, 16)
        out = (first << 8) + last
        yield "leaf", i, last, 0, out, out


    def visit(i, forward):
        left, right = 7160 + (i-1) % 216, 7160 + i
        if not forward:
            left, right = right, left
        return "PH"*left + "H" + "HP"*right
    f, b, a = visit(0, True), visit(215, False), visit(71, True)
    for gap in (0, 1, 7):
        for ss in ([], [""], [f], [f+b, a], [b, "", a+f]):
            yield "strands", gap, "x" + ("P"*gap).join(ss)


if __name__ == "__main__":
    lines = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "PathCostCheck.lean"],
        cwd=Path(__file__).parent, text=True,
    )
    counts = Counter()
    for line, row in zip(lines.splitlines(), expected(), strict=True):
        if line != " ".join(map(str, row)):
            raise ValueError((line[:120], str(row)[:120]))
        counts[row[0]] += 1
    print(sum(counts.values()), dict(counts))
