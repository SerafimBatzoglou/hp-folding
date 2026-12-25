"""Independent small-graph rotations, paths and exact count distributions."""
from fractions import Fraction
from pathlib import Path
from random import Random
from subprocess import run


def rot(x, p):
    if p < 24:  # holding step
        return x, p
    tag, i = divmod(p, 3)
    if tag & 2:  # swap is the global graph
        x, i = i, x
    elif tag & 1:
        # First family swaps (0,1) with (2,0), then (2,0) with (1,2).
        cycle = [(0, 1), (1, 2), (2, 0)]
        if (x, i) in cycle:
            pos = cycle.index((x, i))
            x, i = cycle[(pos+(1 if tag & 4 else -1)) % 3]
    elif (x, i) in ((0, 0), (2, 2)):
        x, i = 2-x, 2-i
    return x, 3*(tag ^ 4)+i


def marked(h, v, p):
    return (h >> (48*v+p)) & 1


def counts(h, length):
    # Histograms of accumulated hits at the current vertex, with uniform start.
    # The complete global component gives gap 2, hence b=1/2, rate 3/4 and K=8.
    dist = [[1] for _ in range(3)]
    delta = Fraction(h.bit_count(), 144)
    for n in range(length+1):
        total = 3*48**n
        hist = list(map(sum, zip(*dist)))
        assert sum(hist) == total
        first = Fraction(sum(i*b for i, b in enumerate(hist)), total)
        second = Fraction(sum(i*i*b for i, b in enumerate(hist)), total)
        assert first == n*delta
        assert second <= 17*first+first**2
        assert (total-hist[0])*second >= total*first**2
        if n == length:
            break
        out = [[0]*(n+2) for _ in range(3)]
        for v, row in enumerate(dist):
            for p in range(48):
                y = rot(v, p)[0]
                a = marked(h, v, p)
                for j, m in enumerate(row):
                    out[y][j+a] += m
        dist = out


def main():
    rng = Random(1309)
    labels = [0, 2**144-1, (1 << 48)-1, 1 << 143, 1 << 96, 1]
    labels += [rng.getrandbits(144) for _ in range(20)]
    for h in labels:
        counts(h, 16)
    cases = []
    for x in range(3):
        for p in range(48):
            assert rot(*rot(x, p)) == (x, p)
            for n in (0, 1, 3, 16, 31):
                path = [rng.randrange(48) for _ in range(n)]
                cases.append([rng.choice(labels), x, p] + path)
    data = "".join(" ".join(map(str, c))+"\n" for c in cases)
    result = run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                  "--run", "MixCheck.lean"], input=data, stdout=-1, text=True, check=True,
                 cwd=Path(__file__).resolve().parent)
    lines = result.stdout.splitlines()
    assert len(lines) == len(cases)
    for (h, x, p, *path), line in zip(cases, lines):
        expected = rot(x, p)
        m = 0
        for i in path:
            m += marked(h, x, i)
            x = rot(x, i)[0]
        assert tuple(map(int, line.split())) == expected + (m, 1), (line, expected, m)
    print("144 reversible ports,", len(cases), "Lean paths,", 17*len(labels), "exact histograms")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
