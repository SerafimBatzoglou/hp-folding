"""All-length two-thirds constructor. Build mobile_solver as in THEOREM.md."""
from pathlib import Path
from subprocess import run
from sys import stdin
from layouts import adjacent, decode, library, render
from rows import ends, score

DEFAULT = Path(__file__).resolve().parent / ".scratch" / "mobile_solver"


def checked(word, path, credit):
    if len(path) != len(word) or len(set(path)) != len(word):
        raise ValueError("wrong length or collision")
    if not all(adjacent(p, q) for p, q in zip(path, path[1:])):
        raise ValueError("nonunit step")
    actual = score(word, path)
    if actual < credit:
        raise ValueError("overstated graph credit")
    return actual, path


def candidates(word, parts, flags, stream):
    left, gaps, right = parts
    if not flags:
        yield 0, [(i, 0) for i in range(len(word))]
        return
    for backward in (False, True):
        credit, steps, rays = next(stream).split()
        if backward:
            spec = decode(flags[::-1], steps, rays)
            path = render(right, gaps[::-1], left, spec)[::-1]
        else:
            spec = decode(flags, steps, rays)
            path = render(left, gaps, right, spec)
        yield checked(word, path, int(credit))
    if len(flags) <= 25 and flags in library():
        entry, backward = library()[flags]
        if backward:
            path = render(right, gaps[::-1], left, entry[:4])[::-1]
        else:
            path = render(left, gaps, right, entry[:4])
        yield checked(word, path, entry[4])


def plans(words, executable=DEFAULT):
    """Yield the candidate (contact count, path) pairs for each input."""
    if not __debug__:
        raise RuntimeError("enable assertions")
    inputs = []
    lines = []
    for word in words:
        parts = ends(word)
        flags = "".join("0SL"[min(n, 2)] for n in parts[1])
        inputs.append((word, parts, flags))
        if flags:
            lines.extend([flags, flags[::-1]])
    results = []
    if lines:
        p = run([str(executable)], text=True, capture_output=True, check=True,
                input="".join(x + "\n" for x in lines))
        results = p.stdout.splitlines()
        if len(lines) != len(results):
            raise ValueError("wrong number of plans")
    stream = iter(results)
    for word, parts, flags in inputs:
        yield list(candidates(word, parts, flags, stream))


def fold(word, executable=DEFAULT):
    """Return a self-avoiding triangular-lattice path in chain order."""
    return max(next(plans([word], executable)), key=lambda x: x[0])[1]


if __name__ == "__main__":
    for choices in plans(line.rstrip("\n") for line in stdin):
        value, path = max(choices, key=lambda x: x[0])
        print(value, *(x for p in path for x in p))
