"""Exhaustive small thresholds and targeted mutations for the batch reduction."""

from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from audit_lane_paths import PREAMBLE
from lane_sheets import row, proof, plain, bounds


def check():
    assert __debug__
    tests = [PREAMBLE.replace("LaneBatch", "LanePair")]
    with TemporaryDirectory(dir="../.scratch") as tmp:
        tmp = Path(tmp)
        exe = tmp / "candidate"
        run(
            [
                "clang++",
                "-O3",
                "-std=c++17",
                "-Wall",
                "-Wextra",
                "-Werror",
                "lane_orders.cpp",
                "-o",
                exe,
            ],
            check=True,
        )
        for m, d in ((16, 11), (17, 12)):
            source = run(
                [exe, str(m), str(d)], capture_output=True, text=True, check=True
            )
            print(source.stderr.splitlines()[-1], flush=True)
            batch = [row(line, m, d) for line in source.stdout.splitlines()]
            a, b = bounds(batch[0])[0], bounds(batch[-1])[1]
            assert a == 0 and b == 1 << (2 * m)
            assert all(bounds(x)[1] == bounds(y)[0] for x, y in zip(batch, batch[1:]))
            tests.append(proof(batch, m, d, d, f"theorem test{m}"))
            tests.append(
                f"example : SquareFold.Circle.Orbit.AtScore {m} {d} := Range.enough test{m}\n"
            )
        attacked = 0

        def attempt(rows, ok=False, start=None, end=None):
            nonlocal attacked
            if not ok:
                attacked += 1
            a, b = bounds(rows[0])[0], bounds(rows[-1])[1]
            a = start if start is not None else a
            b = end if end is not None else b
            tests.append(
                f"example : Sheet.test {plain(rows)} {len(rows)} {m} {d} {d} {a} {b} = {str(ok).lower()} := by decide +kernel\n"
            )

        # Isolate a genuine rotation and a split with three leaves.
        i = next(i for i, x in enumerate(batch) if x[2] and i >= 4)
        j = next(i for i, x in enumerate(batch) if x[3] * x[4] and x[9] and i >= 4)
        for pivot in (i, j):
            subset = batch[pivot - 3 : pivot + 4]
            attempt(subset, True)
            attempt(subset[:3] + subset[4:])  # missing middle
            attempt(subset[:4] + subset[3:])  # duplicated middle
            attempt(subset, start=bounds(subset[0])[0] + 1)
            attempt(subset, end=bounds(subset[-1])[1] - 1)
            for index in [2] if pivot == i else [0, 1, 5, 6, 9, 11, 17, 23]:
                edit = [x[:] for x in subset]
                assert edit[3][index]
                edit[3][index] = 0
                attempt(edit)
        path = tmp / "Sheets.lean"
        path.write_text("".join(tests))
        run(
            ["lake", "env", "lean", "-DwarningAsError=true", "-M4096", path], check=True
        )
    print(attacked, "mutations rejected, both controls accepted")


if __name__ == "__main__":
    check()
