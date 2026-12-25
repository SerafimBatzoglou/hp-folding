"""Regenerate and check ordinary-row BURST certificates in a scratch directory.

Run with PYTHONPATH=. from HP3D. The search and its independent replay
are development tools outside the Lean trust boundary.
"""

from pathlib import Path
import subprocess
import sys


def model(out):
    # Recover physical rows and their payments from the independent
    # geometry checks. The checker works in physical units including
    # the row length, with no initial prices.
    from joint_prefix import EXTENDED
    from retained_checks import geometry
    from lookahead_checks import geometry as complete

    text, words, normal = geometry()
    lines = text.splitlines()
    growth = [
        list(map(int, row.split())) for row in complete(growth=True).splitlines()[-723:]
    ]
    assert len(EXTENDED) == len(set(EXTENDED)) == 175
    with out.open("w") as f:
        for j in EXTENDED:
            k = int(lines[1 + j].split()[0])
            masks = sorted(int("".join(map(str, v)), 2) for v in words[j])
            assert all(len(v) == k - 1 for v in words[j])
            print(j, k, len(masks), *masks, file=f)
        for gate in [*normal, growth]:
            for i in EXTENDED:
                print(*(gate[j][i] for j in EXTENDED), file=f)


def main(folder, rounds):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    folder.mkdir(parents=True, exist_ok=True)
    for stem in ("strip_burst", "check_strip_burst"):
        subprocess.run(
            [
                "clang++", "-O3", "-std=c++17", "-Wall", "-Wextra",
                Path(__file__).with_name(stem + ".cpp"), "-o", folder / stem,
            ],
            check=True,
        )
    from joint_prefix import EXTENDED, forward

    data = "\n".join(forward(EXTENDED, steep=True))
    proof = folder / "proof"
    with proof.open("w") as f:
        subprocess.run(
            [folder / "strip_burst", str(rounds)],
            input=data, stdout=f, text=True, check=True,
        )
    model(folder / "geometry")
    subprocess.run(
        [folder / "check_strip_burst", folder / "geometry", proof], check=True
    )


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(), int(sys.argv[2]))
