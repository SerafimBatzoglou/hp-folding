"""Adversarial comparisons against the generated graph and actual back-map."""
from itertools import product
from pathlib import Path
from random import Random
from subprocess import run

from table_check import decode, ev


def bit(n, k):
    return (n >> k) & 1


def expected(w, t, r, edge, row, col, *m):
    # Vertex 0 is read through a negated raw bit, even on both ends of a loop.
    v = int(edge != 0)
    ra, rb = 1-bit(w, 0), decode(w >> 4)
    relation = (r >> (edge*4)) & 15
    p = 8 + 16*edge
    bases = [0, 4*v, p]
    if row < 3:
        a, b, z = m[3*row:3*row+3]
        base = bases[row]
        top = 15 if row == 2 else 3
        masks = [(a ^ b, a, b, a), (a ^ top, a, a, a), (z ^ (a & b), z, a, b)][col]
        slots = [(base, x) for x in masks]
        rule = col
    elif col < 2:
        s, z = m[3*col], m[6]
        lift = sum(bit(s, (i, j)[col]) << (i*2+j) for i, j in product(range(2), repeat=2))
        slots = [(p, z ^ lift), (p, z), (bases[col], s), (p, z)]
        rule = 0
    else:
        z = m[6]
        slots = [(p, z ^ relation), (p, z), (p, z), (p, z)]
        rule = 1
    addresses = [b+x if b else 0 for b, x in slots]
    raw = [bit(w, a) for a in addresses]
    claimed = [bit(t, j) for j in range(4)]

    def accepts(vals):
        out, a, b, c = [val if base else bit(x, 1-val)
                        for val, (base, x) in zip(vals, slots)]
        return out == [a ^ b, a ^ 1, a ^ (b & c)][rule]

    links = [accepts(claimed) and a == b for a, b in zip(raw, claimed)]
    assert not all(links) or accepts(raw)
    old = bool(bit(relation, ra*2 + (rb if v else ra)))
    return addresses + links + [accepts(raw), ra, rb, w & 1, old]


def main():
    rng = Random(49032)
    cases = []
    perfect = 0
    for edge, row, col, trial in product(range(3), range(4), range(3), range(20)):
        masks = [rng.randrange(4) for _ in range(6)] + [rng.randrange(16) for _ in range(3)]
        w, r = rng.getrandbits(56), rng.getrandbits(12)
        t = trial % 16
        if trial >= 16:
            a, b = divmod(trial-16, 2)
            w = (1-a) | (ev(b, 2) << 4)
            for i in range(3):
                j = 2*a + (b if i else a)
                w |= ev(j, 4) << (8+16*i)
                r |= 1 << (4*i+j)
            names = expected(w, 0, r, edge, row, col, *masks)[:4]
            t = sum(bit(w, x) << i for i, x in enumerate(names))
            out = expected(w, t, r, edge, row, col, *masks)
            assert all(out[4:9]) and out[9:] == [a, b, 1-a, True]
            perfect += 1
        cases.append([w, t, r, edge, row, col] + masks)
    data = "".join(" ".join(map(str, c))+"\n" for c in cases)
    result = run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                  "--run", "NetworkCheck.lean"], input=data, stdout=-1, text=True, check=True,
                 cwd=Path(__file__).resolve().parent)
    lines = result.stdout.splitlines()
    assert len(lines) == len(cases)
    for row, case in zip(lines, cases):
        assert row.split() == [str(x).lower() for x in expected(*case)], (case, row, expected(*case))
    print(len(cases), "query groups,", len(cases)*4, "binary edges,", perfect, "perfect groups")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
