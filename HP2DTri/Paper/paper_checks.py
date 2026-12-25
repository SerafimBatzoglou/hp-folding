"""Recompute Table 1, the component statistics and examples after replay_mobile.sh."""
import argparse
from collections import Counter
from hashlib import sha256
from math import isqrt
from pathlib import Path
import os
import re
from tempfile import TemporaryDirectory
import subprocess
import sys


def triangle(w):
    runs = sum(x == "0" and (i == 0 or w[i-1] != "0") for i, x in enumerate(w))
    B = 4 * len(w) - runs - w.count("L")
    return (B + 7 - (w[0] != "0") - (w[-1] != "0")) // 2


def individual(root):
    counts = Counter()
    wins = [0, 0, 0]
    leaves = {}
    for line in (root / ".scratch/mobile-leaves").read_text().splitlines():
        w, s = line.split()
        assert 1 <= len(w) <= 34 and set(w) <= set("0SL") and w not in leaves
        u = int(s)
        leaves[w] = u
        counts[len(w)] += 1
        h = len(w) + 1
        simple = 3*h - w.count("0") - (isqrt(12*h - 4) + 1)
        a = triangle(w)
        b = min(a, simple)
        assert 0 <= u <= b
        wins[0] += u < a
        wins[1] += u < b
        wins[2] += (2*u + 2) // 3 < (2*b + 2) // 3
    assert wins == [38938, 2136, 1518] and sum(counts.values()) == 41754
    print("Improvements vs triangle, vs both, and in integer target:", *wins)
    assert leaves["LLLLLSS"] == 14 and leaves["00" + "L"*9] == 19
    return counts


def table(log, leaves, catalog):
    assert "Completed the two-thirds replay" in log
    printed = re.findall(r"(\d+) gaps, (\d+) profiles, minimum -?\d+, "
                         r"refined (\d+), layouts (\d+)", log)
    layers = {int(i): (int(n), int(r), int(c)) for i, n, r, c in printed}
    assert len(layers) == len(printed)
    links, calls, tests, rev, cats = map(int, re.search(
        r"(\d+) checked links, (\d+) family calls, (\d+) direct checks, "
        r"(\d+) reversals, (\d+) layouts", log).groups())
    assert (links, calls, tests, rev, cats) == (407055, 3037579, 41754, 1328, 1008)
    assert (tests-rev, rev-cats) == (40426, 320)
    assert links % 3 == 0
    # Every layer except the last sends three links per node to the next
    # layer. The replay prints only selected lengths after 35.
    nodes = links // 3 + layers[71][0] - 1
    last = nodes - sum(layers[i][0] for i in range(1, 35))
    by_length = Counter(map(len, catalog))
    assert min(by_length) == 7 and max(by_length) == 25
    assert all(by_length[i] == c for i, (_, _, c) in layers.items())
    assert all(r == 0 for i, (_, r, _) in layers.items() if i >= 35)
    layers[0] = (1, 0, 0)
    print("Gaps    Nodes   Links  Opened  Leaves  Catalogue")
    rows = []
    for lo, hi in [(1, 6), (7, 12), (13, 18), (19, 25), (26, 34), (35, 71)]:
        group = range(lo, hi+1)
        n = last if lo == 35 else sum(layers[i][0] for i in group)
        incoming = 3*(n + layers[lo-1][0] - layers[hi][0])
        opened = sum(layers[i][1] for i in group if i in layers)
        row = n, incoming, opened, sum(leaves[i] for i in group), sum(by_length[i] for i in group)
        rows.append(row)
        print(f"{lo:2}-{hi:2}", *(f"{v:7}" for v in row))
    assert rows == [(410, 609, 303, 504, 0), (4502, 10860, 1729, 7252, 317),
                    (10969, 28944, 1638, 19879, 558), (23919, 68640, 949, 13263, 133),
                    (23087, 73905, 143, 856, 0), (75693, 224097, 0, 0, 0)]
    totals = tuple(map(sum, zip(*rows)))
    print("Total", *(f"{v:7}" for v in totals))
    assert totals == (138580, links, 4762, tests, cats)


def examples(root, catalog):
    from layouts import render
    from mobile_leaves import bound
    from rows import score
    w = "LLLLLSS"
    other = "00" + "L"*9
    patterns = ["L00", "L0S", "L0L", w, w[::-1], other, other[::-1], "0L00SS", "0L00LS"]
    rows = subprocess.run([str(root / ".scratch/mobile_solver")], text=True, check=True,
                          input="".join(s + "\n" for s in patterns),
                          capture_output=True).stdout.splitlines()
    assert [int(line.split()[0]) for line in rows] == [3, 4, 4, 9, 9, 13, 13, 9, 9]
    assert rows[3].split()[1] == "2054515120133102004"
    assert (triangle(w), bound(w), triangle(other), bound(other)) == (14, 14, 20, 19)
    spec, backwards = catalog[w]
    assert not backwards and spec[-1] == 11
    for gaps in [[2]*5 + [1, 1], [2, 3, 2, 5, 6, 1, 1]]:
        word = "H" + "".join("P"*g + "H" for g in gaps)
        path = render(0, gaps, 0, spec[:-1])
        assert len(word) == len(path) == len(set(path)) and score(word, path) == 11
    print("Graph credits, bounds and catalogue examples agree.")


def small_layers(root):
    # Use the replay's graph and layer constructors without running its main.
    library, sep, _ = (root / "mobile_cover.cpp").read_text().partition("\nint main(")
    assert sep
    driver = Path(__file__).with_name("small_layers.cpp").read_text()
    with TemporaryDirectory(dir=root / ".scratch") as tmp:
        exe = Path(tmp) / "small_layers"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-x", "c++",
                        "-", "-o", str(exe)], cwd=root, text=True, check=True,
                       input=library + "\n" + driver)
        print(subprocess.check_output([str(exe)], cwd=root, text=True).strip())


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--transcript", type=Path)
    opts = parser.parse_args()
    root = opts.root.resolve()
    sys.path.insert(0, str(root))
    from layouts import library
    transcript = (opts.transcript or root / "MOBILE_REPLAY.txt").read_text()
    assert transcript == (root / "MOBILE_REPLAY.txt").read_text()
    raw = (root / "mobile.txt").read_bytes()
    assert len(raw) == 31226 and len(raw.splitlines()) == 519
    assert sha256(raw).hexdigest() == "c74a267724e7f22b506eef27c2de6cd02a99dac07ee45d57ec816c0dd33c957b"
    catalog = library()
    assert len(catalog) == 1008
    table(transcript, individual(root), catalog)
    examples(root, catalog)
    from fold_examples import check_solver
    check_solver(root / '.scratch/mobile_solver')
    small_layers(root)


if __name__ == "__main__":
    main()
