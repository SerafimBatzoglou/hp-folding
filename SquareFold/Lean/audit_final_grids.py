"""Check the exceptional tables at target 22 with signed inequalities."""

from pathlib import Path
import re

from audit_mixed_gaps import boundaries, check
from audit_mixed_edges import test


def read(tag, kind):
    src = Path("SquareFold/Final" + tag + ".lean").read_text()
    for m in re.finditer(
        r" : "
        + kind
        + r' ((?:\d+ )+):= by[^"]+?mixed_replay w q \[([^\]]+)\] "([^"]+)"',
        src,
    ):
        yield tuple(map(int, m[1].split())), m[2].split(","), m[3].splitlines()


def run():
    assert __debug__
    checks = check(14, 27, 11, 5, True)
    [(nums, keys, rows)] = read("One", "Cell")
    assert nums == (16, 24, 12, 7, 0, 0) and keys == ["l"]
    checks += test(rows, 16, 24, 12, [(0, 1, -8, 1, 0)])

    need = {(5, 0, 5)} | {
        (i - 1, j, 5 - i) for i in range(1, 6) for j in range(i, 9 + i)
    }
    for (n, a, t, e, j, g), keys, rows in read("Firm", "FirmCell"):
        assert (n, a, t) == (14, 25, 11) and keys == ["a", "b"]
        need.remove((e, j, g))
        checks += test(rows, n, a, t, [(e, 1, 0, 0, 0), (j + g, 1, 0, j, 0)])
    assert not need
    need = {
        (i, j, h)
        for j in range(14)
        for i in range(j + 1)
        for h in range(8 if i < j else 1)
    }
    for (n, a, t, e, L, i, j, h), keys, rows in read("Joint", "JointCell"):
        assert (n, a, t, e, L) == (14, 26, 11, 3, 7)
        assert keys == ["f0", "f1", "f2", "f3", "f4", "l", "r"]
        need.remove((i, j, h))
        first = i if h else j
        marks = boundaries(0, 3) + [
            (first, 1, -(h or 8), first + 1, 0),
            (j, 1, h - 8, j + 1, 0),
        ]
        checks += test(rows, n, a, t, marks)
    assert not need
    print(checks)


if __name__ == "__main__":
    run()
