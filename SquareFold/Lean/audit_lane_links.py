"""End-to-end check and kernel rejection tests for three-block implications."""

from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from link_sheets import edges, generate, candidate, dense, region
from replay_links import rows as expand


def audit(compact=False, quick=False):
    assert __debug__
    with TemporaryDirectory(dir="../.scratch") as tmp:
        base = Path(tmp)
        flags = ["clang++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror"]
        for name in ("lane_links", "paths"):
            run([*flags, name + ".cpp", "-o", base / name], check=True)
        path = base / "table.bin"
        with path.open("wb") as out:
            text = run(
                [
                    base / "lane_links",
                    *(["--quick"] if quick else []),
                    "13",
                    "10",
                    "11",
                ],
                stdout=out,
                stderr=-1,
                check=True,
            ).stderr
        print(text.decode().split("m 13")[-1])
        generate(path, 13, 10, base / "paths", directory=base, compact=compact)
        file = base / "Batch13W10Tail000.lean"
        tests = [file.read_text()]
        chain = []
        with path.open("rb") as stream:
            for row in edges(stream):
                chain.append(row)
                if row[9] == 0:
                    if len(chain) >= 6:
                        break
                    chain = []
        assert len(chain) >= 6
        a, b = region(chain)

        if compact:
            data = "  apply Edge.proves (s := " + dense(chain, 10) + ")"
            assert list(expand(data, len(chain), 10)) == chain

        def test(rows, ok=False):
            encoding = dense(rows, 10) if compact else candidate(rows)
            tests.append(
                f"example : Edge.test {encoding} {len(rows)} 13 10 10 {a} {b} = {str(ok).lower()} := by decide +kernel\n"
            )

        test(chain, True)
        for j in range(len(chain)):
            test(chain[:j] + chain[j + 1 :])
            test(chain[:j] + [chain[j]] + chain[j:])
        test(chain[::-1])
        for col in (0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16):
            changed = [r[:] for r in chain]
            if col == 16:
                changed[2][15:18] = [0] * 3
            else:
                changed[2][col] ^= 1
            test(changed)
        file.write_text("".join(tests))
        run(["lake", "env", "lean", "-DwarningAsError=true", file], check=True)
        print(len(tests) - 2, "mutations rejected, intact chain accepted")


if __name__ == "__main__":
    import argparse

    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--compact", action="store_true")
    p.add_argument("--quick", action="store_true")
    audit(**vars(p.parse_args()))
