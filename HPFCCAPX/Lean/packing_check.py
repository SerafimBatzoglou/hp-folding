"""Independent graph-stage checks on the complete tripartite graph K(2,2,2)."""
from itertools import product
from pathlib import Path
from random import Random
from subprocess import check_output


def reference(table):
    # 0 and 1 give the chosen middle vertex. 2 is absent. The
    # remaining inputs corrupt the phase, kind or an endpoint.
    answers = []
    for i, b in enumerate(table):
        if b < 2:
            a, c = divmod(i, 2)
            answers.append({("ab", a, b), ("bc", b, c), ("ac", a, c)})
        else:
            answers.append(set())
    kept = []
    for i, edges in enumerate(answers):
        if edges and all(edges.isdisjoint(v) for j, v in enumerate(answers) if j != i):
            a, c = divmod(i, 2)
            b = table[i]
            kept.append(str(4*(2*a+b) + 2*b+c))
        else:
            kept.append("-")
    return ",".join(kept)


def suite():
    clean = list(product(range(3), repeat=4))
    for j, row in enumerate(clean):
        yield row, clean[(5*j+1) % len(clean)], clean[(11*j+2) % len(clean)]
    for i, error in product(range(4), range(2, 9)):
        row = [0, 1, 1, 0]
        row[i] = error
        yield tuple(row), (2,)*4, (2,)*4
    rng = Random(91827)
    for _ in range(144):
        yield tuple(tuple(rng.randrange(9) for _ in range(4)) for _ in range(3))


def main():
    trials = list(suite())
    data = "".join(" ".join(map(str, sum(test, ())))+"\n" for test in trials)
    actual = check_output(["lake", "env", "lean", "-DautoImplicit=false",
                           "-DwarningAsError=true", "--run", "PackingCheck.lean"],
                          input=data, text=True, cwd=Path(__file__).resolve().parent).splitlines()
    assert len(actual) == len(trials)
    for test, line in zip(trials, actual):
        expected = list(map(reference, test))
        best = min(expected, key=lambda x: x.count("-"))
        assert line.split() == expected + [best], (test, expected, best, line)
    # Change only the (0,0) candidate of a perfect packing. This
    # one conflict spoils two neighbors and saturates factor three.
    assert reference([1, 0, 0, 1]).count("-") == 0
    assert reference([0, 0, 0, 1]).count("-") == 3
    print(3*len(trials), "phase packings and", len(trials), "largest selections match")


if __name__ == "__main__":
    main()
