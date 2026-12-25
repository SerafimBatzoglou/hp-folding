"""Check a consecutive part of the generated proof, one worker at a time.
Run from Lean. The generator log is used only for cross-checks.
"""

import argparse, os, subprocess, time
from pathlib import Path
from replay_links import audit


def check(
    log,
    m,
    t,
    first=0,
    stop=None,
    count=12,
    stride=100,
    wait=0,
    lower=0,
    upper=None,
    segment="",
):
    assert __debug__ and 0 <= first and count >= 1 and stride >= 0
    final = (1 << (m * 2)) if upper is None else upper
    assert 0 <= lower < final <= 1 << (m * 2)
    group = f"Batch{m}W{t}{segment}Tail"
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    start = first
    until = time.monotonic() + wait
    while stop is None or start < stop:
        lines = log.read_text().splitlines()
        j = min(len(lines), start + count)
        if stop is not None:
            j = min(j, stop)

        def row(idx):
            if idx < 0:
                return (0, 0, 0, lower)
            name, _, a, b, c, d, length = lines[idx].split()
            assert name == group + f"{idx:03}"
            assert Path("SquareFold", name + ".lean").stat().st_size == int(length)
            return tuple(map(int, (a, b, c, d)))

        if j <= start or (j < start + count and j != stop and row(j - 1)[3] != final):
            if time.monotonic() >= until:
                raise TimeoutError(f"Waiting for {group} part {start}")
            time.sleep(5)
            continue
        old = row(start - 1)
        new = row(j - 1)
        assert lower <= old[3] < new[3] <= final
        names = [group + f"{i:03}" for i in range(start, j)]
        print("building", names[-1], flush=True)
        subprocess.run(
            ["lake", "build", "SquareFold." + names[-1]], check=True, env=env
        )
        files = [Path("SquareFold", name + ".lean") for name in names]
        actual, total = audit(files, stride, old[3])
        assert actual == new[3]
        assert total["chains"] + total["rotations"] + total["fixed"] == new[0] - old[0]
        assert total["orders"] + total["rotations"] + total["fixed"] == new[1] - old[1]
        assert total["paths"] + total["spacing leaves"] == new[2] - old[2]
        print("checked", start, j, *new, dict(total), flush=True)
        start = j
        until = time.monotonic() + wait
        if new[3] == final:
            break


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("log", type=Path)
    p.add_argument("m", type=int)
    p.add_argument("t", type=int)
    p.add_argument("--first", type=int, default=0)
    p.add_argument("--stop", type=int, help="exclusive module index")
    p.add_argument("--count", type=int, default=12)
    p.add_argument("--stride", type=int, default=100)
    p.add_argument(
        "--wait", type=int, default=0, help="seconds to wait for more complete modules"
    )
    p.add_argument("--lower", type=int, default=0)
    p.add_argument("--upper", type=int)
    p.add_argument("--segment", default="")
    check(**vars(p.parse_args()))
