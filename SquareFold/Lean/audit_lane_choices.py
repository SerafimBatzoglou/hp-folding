"""Mixed periods and spacing cases. Use only the printed individual
certificates, then check the predicted success mask with the Lean kernel.
"""

from audit_lane_paths import PREAMBLE, sample, fields
from pathlib import Path
from collections import Counter
import subprocess, tempfile


def choice(rows, depth=14):
    if not rows or len(rows) > 3:
        return
    count = len(rows)
    if count > 1 and rows[0][1].bit_count() + rows[0][2].bit_count() > 1:
        rows = rows[-1:] + rows[:-1]
    q, s, l, _ = rows[0]
    if s.bit_count() + l.bit_count() != (count > 1):
        return
    assert not (s and l)
    y = rows[1][1] ^ l if count > 1 else 0
    assignments = [(s, l), (l | y, s), (l, s | y)]
    assert all(row[:3] == (q, *assignments[i]) for i, row in enumerate(rows))
    assert bool(y) == (count == 3)
    arrays = [fields(*row,depth=depth)[3:6] for row in rows]
    paths = sum(arrays + [(0, 0, 0)] * (3 - count), ())
    return [len(q), int(q[::-1], 2), s, l, y, *paths]


def example(batch, answers):
    def literal(xs):
        return '(pack%"' + "".join(f"{y:032x}" for y in reversed(xs)) + '")'

    n = len(batch)
    k, c, s, l, y, *cols = [literal(column) for column in zip(*batch)]
    rest = ",".join("⟨" + ",".join(cols[j : j + 3]) + "⟩" for j in (0, 3, 6))
    return f"example : Choices.trial ⟨{s},{l},{y},{rest}⟩ {n} 14 14 {k} {c} = {literal(answers)} := by decide +kernel\n"


def run():
    assert __debug__
    seen = Counter()
    batch = []
    for group in sample(True):
        row = choice(group)
        if row:
            # The sampled old subtree has only one-leaf and three-leaf
            # nodes, the latter always refining the unit branch. Refine
            # some unconditional paths on real color changes to exercise
            # the opposite split and both two-leaf orderings.
            count = len(group)
            if count == 1 and len(batch) % 4:
                n, c = row[:2]
                switches = [1 << j for j in range(n) if (c>>j ^ c>>((j+1)%n)) & 1]
                assert len(switches) >= 2
                row[2 if len(batch) % 4 != 2 else 3] = switches[0]
                row[8:11] = row[5:8]
                count = 2
                if len(batch) % 4 == 3:
                    row[4] = switches[1]
                    row[11:14] = row[5:8]
                    count = 3
            kind = (count, bool(row[2]))
            seen[kind] += 1
            batch.append(row)
            if len(batch) == 4096:
                break
    assert len(seen) == 5 and len(batch) == 4096
    print(
        len(batch),
        "orders with spacing decisions",
        seen,
        "periods",
        sorted({r[0] for r in batch}),
        flush=True,
    )
    tests = [example(batch, [1] * len(batch))]
    attack = [row[:] for row in batch]
    answers = []
    for i, row in enumerate(attack):
        if i % 5 == 0:
            answers.append(1)
            continue
        answers.append(0)
        if i % 5 == 1:
            row[2] = row[3] = 1  # incompatible hypotheses
        elif i % 5 == 2:
            row[4] = 3  # two pivots in one slot
        elif i % 5 == 3:
            row[1] |= 1 << row[0]  # extra bit beyond the period
        else:
            # Delete the last required path, including in the three-leaf case.
            row[12 if row[4] else 9 if row[2] or row[3] else 6] = 0
    tests.append(example(attack, answers))
    with tempfile.TemporaryDirectory(dir="../.scratch") as tmp:
        path = Path(tmp) / "Choices.lean"
        path.write_text(PREAMBLE.replace("LaneBatch", "LaneChoices") + "".join(tests))
        subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", str(path)], check=True
        )
    print(answers.count(0), "mutations rejected,", sum(answers), "controls")


if __name__ == "__main__":
    run()
