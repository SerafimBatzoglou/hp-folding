"""Combined T9 through T11 results. Build frontier_fold as in FLEX.md."""

from sys import stdin
from five import candidates, DEFAULT
from rows import score
from short import fold as short_fold


def fold(w, executable=DEFAULT):
    paths = list(candidates(w, executable, flexible=True))
    if w.count("H") <= 19:
        extra = short_fold(w)
        if extra is not None:
            paths.append(extra)
    return max(paths, key=lambda p: score(w, p))


if __name__ == "__main__":
    for line in stdin:
        word = line.rstrip("\n")
        path = fold(word)
        print(score(word, path), *(i for p in path for i in p))
