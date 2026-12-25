"""Interrupt compact certificate generation, resume without the binary
file and compare with a direct run. Check the whole joined proof in Lean."""

import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from replay_links import audit


def main():
    assert __debug__
    with TemporaryDirectory(dir="../.scratch") as tmp:
        base = Path(tmp)
        for name in ("lane_links", "paths"):
            subprocess.run(
                [
                    "clang++",
                    "-std=c++17",
                    "-O3",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    name + ".cpp",
                    "-o",
                    base / name,
                ],
                check=True,
            )
        m, t, depth = 13, 10, 11
        f = base / "direct.bin"
        with f.open("wb") as out:
            subprocess.run(
                [base / "lane_links", "--quick", str(m), str(t), str(depth)],
                stdout=out,
                check=True,
            )
        old = base / "old"
        new = base / "new"
        old.mkdir()
        new.mkdir()

        def run(path, directory, *args):
            return subprocess.check_output(
                [
                    "python3",
                    "link_sheets.py",
                    path,
                    str(m),
                    str(t),
                    base / "paths",
                    "--compact",
                    "--size",
                    "40",
                    "--part-size",
                    "2",
                    "--max-nodes",
                    "5",
                    "--directory",
                    directory,
                    *args,
                ]
            )

        direct = run(f, old)
        f.unlink()
        exe = base / "lane_links"
        log = base / "first.log"
        prefix = run(exe, new, "--quick-depth", str(depth), "--limit", "3")
        log.write_bytes(prefix)
        assert len(prefix.splitlines()) == 3 and len(prefix) < len(direct)
        end = run(exe, new, "--quick-depth", str(depth), "--resume", log)
        assert direct == prefix + end
        files = sorted(new.glob("*.lean"))
        assert len(files) == len(direct.splitlines())
        combined = base / "Test.lean"
        with combined.open("w") as text:
            for i, file in enumerate(files):
                data = file.read_text()
                assert data == (old / file.name).read_text()
                text.write(data[data.index("namespace ") :] if i else data)
        subtotal = audit(files, 1)
        assert subtotal[0] == 1 << (2 * m)
        subprocess.run(
            [
                "lake",
                "env",
                "lean",
                "-DautoImplicit=false",
                "-DwarningAsError=true",
                combined,
            ],
            check=True,
        )
        print(
            "resumed after three modules,",
            len(files),
            "identical modules, joined proof accepted",
        )

        # Replace a single stream by three exact half-open ranges.
        # No file receives a proof of the prefix before its own lower key.
        rows = direct.decode().splitlines()
        cuts = [0, int(rows[2].split()[5]), int(rows[6].split()[5]), 1 << (2 * m)]
        segments = base / "segments"
        segments.mkdir()
        proof, names = [], []
        for index, suffix in enumerate(["A", "B", "C"]):
            start, stop = cuts[index : index + 2]
            args = [
                "--quick-depth",
                str(depth),
                "--lower",
                str(start),
                "--upper",
                str(stop),
                "--segment",
                suffix,
            ]
            out = run(exe, segments, *args)
            parts = out.decode().splitlines()
            assert int(parts[-1].split()[5]) == stop
            group = f"Batch{m}W{t}{suffix}"
            generated = sorted(segments.glob(group + "Tail*.lean"))
            end, _ = audit(generated, 1, start)
            assert end == stop
            names.append(f"{group}.total{len(generated)-1}")
            for file in generated:
                data = file.read_text()
                assert "theorem covered" not in data
                proof.append(data[data.index("namespace ") :] if proof else data)

        from make_sheets import together

        def joined(delta=0):
            ranges = list(zip(names, cuts[:-1], strict=True))
            ranges[1] = (names[1], cuts[1] + delta)
            return (
                f"\nnamespace SquareFold.Circle.Orbit\ntheorem segmented : AtScore {m} {t} :=\n"
                f"  Range.enough {together(ranges)}\nend SquareFold.Circle.Orbit\n"
            )

        command = [
            "lake",
            "env",
            "lean",
            "-DautoImplicit=false",
            "-DwarningAsError=true",
            combined,
        ]
        for delta in [0, -1, 1]:
            combined.write_text("".join(proof) + joined(delta))
            result = subprocess.run(command, capture_output=True, text=True)
            if delta == 0:
                assert not result.returncode, result.stdout + result.stderr
            else:
                assert (
                    result.returncode and "mismatch" in result.stdout.lower()
                ), result.stdout
        print("segmented proof accepted, both changes to the first junction rejected")


if __name__ == "__main__":
    main()
