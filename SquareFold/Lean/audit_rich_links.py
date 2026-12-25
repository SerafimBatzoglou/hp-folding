"""Certify the two early exceptional intervals and reject corrupt certificates."""

from collections import Counter
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from link_sheets import TOP
from rich_sheets import rich_body
from replay_rich import rich


def main():
    assert __debug__
    with TemporaryDirectory(dir="../.scratch") as tmp:
        base = Path(tmp)
        for name in ("paths", "rich_links"):
            subprocess.run(
                [
                    "clang++",
                    "-std=c++17",
                    "-O2",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-fsanitize=undefined",
                    "-fno-sanitize-recover=all",
                    name + ".cpp",
                    "-o",
                    base / name,
                ],
                check=True,
            )
        text = (
            TOP.replace("LaneRuns", "LaneRich")
            + "\nnamespace SquareFold.Circle.Orbit.Trial\nopen Partial\n"
        )
        total = Counter()
        with subprocess.Popen(
            [base / "rich_links"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
        ) as p:
            for j, (k, x) in enumerate([(10, 134130346), (19, 89478144)]):
                bits = f"{(x<<k)+(1<<k)-1:056b}"[::-1]
                assert bits.count("1") == 28
                proof = rich_body(f"link{j}", 28, 21, k, x, bits, base / "paths", p)
                text += proof
                line = proof.splitlines()[2]
                rich(28, 21, x << k, (x + 1) << k, line, total)
                tree = line.removeprefix("    (tree := ").removesuffix(") (by decide)")

                def damaged(t, expr):
                    assert t != 21 or expr != tree
                    return f"example : Refine.pay {t} (fixedColor 28 {k} {x} true) empty [] [] {expr} = false := by decide +kernel\n"

                text += damaged(22, tree)
                text += damaged(
                    21,
                    re.sub(
                        r"(\.rich ⟨)(\d+),(\d+),", r"\g<1>\g<2>,\g<2>,", tree, count=1
                    ),
                )
                text += damaged(21, tree.replace(".odd ", ".even ", 1))
            p.stdin.close()
            assert p.wait() == 0
        file = base / "Test.lean"
        file.write_text(text + "end SquareFold.Circle.Orbit.Trial\n")
        print(total, flush=True)
        subprocess.run(
            [
                "lake",
                "env",
                "lean",
                "-DautoImplicit=false",
                "-DwarningAsError=true",
                file,
            ],
            check=True,
        )
        print("Two complete intervals accepted, six mutations rejected")


if __name__ == "__main__":
    main()
