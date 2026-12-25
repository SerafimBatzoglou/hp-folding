"""Polynomial-time 5/8 triangular HP folding. Build frontier_fold as in FIVE.md."""

from pathlib import Path
from subprocess import run
from sys import stdin
from algorithm import fold as end_fold
from rows import score
from wide import fold as wide_fold

DEFAULT = Path(__file__).resolve().parent / ".scratch" / "frontier_fold"


def candidates(w, executable=DEFAULT, flexible=False):
    if set(w) - {"H", "P"}:
        raise ValueError("expected H or P")
    yield end_fold(w)
    if w.count("H") <= 71:
        special = wide_fold(w)
        if special is not None:
            yield special
    data = run(
        [str(executable)] + (["--flex"] if flexible else []),
        input=w + "\n" + w[::-1] + "\n",
        text=True,
        check=True,
        capture_output=True,
    )
    lines = data.stdout.splitlines()
    if len(lines) != 2:
        raise RuntimeError("expected two frontier walks")
    for i, line in enumerate(lines):
        total, *coords = map(int, line.split())
        p = list(zip(coords[::2], coords[1::2]))
        if i:
            p.reverse()
        if len(p) != len(w) or score(w, p) != total:
            raise RuntimeError("inconsistent frontier output")
        yield p


def fold(w, executable=DEFAULT):
    return max(candidates(w, executable), key=lambda p: score(w, p))


if __name__ == "__main__":
    for line in stdin:
        word = line.rstrip("\n")
        path = fold(word)
        print(score(word, path), *(i for p in path for i in p))
