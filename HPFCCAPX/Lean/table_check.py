"""Compare actual four-bit queries and decoding to direct binary mask calculations."""
from itertools import product
from pathlib import Path
from random import Random
from subprocess import run


def ev(i, n):
    return sum(((mask >> i) & 1) << mask for mask in range(2**n))


def decode(w):
    # Only exact matches are within 1/32 on a two-label table.
    return int((w & 15) == ev(1, 2))


def reference(w, r, row, col, *masks):
    if row < 3:
        start = [0, 4, 8][row]
        top = [3, 3, 15][row]
        a, b, z = masks[3*row:3*row+3]
        xs = [(a ^ b, a, b, a), (a ^ top, a, a, a), (z ^ (a & b), z, a, b)][col]
        addresses = [start+x for x in xs]
        kind = col
    else:
        z = masks[6]
        if col < 2:
            s = masks[3*col]
            lifted = sum(((s >> p[col]) & 1) << (2*p[0]+p[1])
                         for p in product(range(2), repeat=2))
            addresses = [8+(z ^ lifted), 8+z, 4*col+s, 8+z]
            kind = 0
        else:
            addresses = [8+(z ^ r), 8+z, 8+z, 8+z]
            kind = 1
    t, a, b, c = [(w >> x) & 1 for x in addresses]
    ok = t == [a ^ b, a ^ 1, a ^ (b & c)][kind]
    return addresses + [str(ok).lower(), decode(w), decode(w >> 4)]


def candidate_tables(n):
    # Failure below 1/768 forces complement and additivity rates below 1/64.
    # Exhaust both endpoints (16 choices each) and the private table (65536)
    # separately. Filter first so even the empty relation is cheap.
    count = 2**n
    out = []
    for w in range(2**count):
        word = [(w >> j) & 1 for j in range(count)]
        if 64*sum(a == b for a, b in zip(word, reversed(word))) >= count:
            continue
        add = sum(word[x ^ y] != word[x] ^ word[y] for x in range(count) for y in range(count))
        if 64*add >= count**2:
            mul = count**3
        else:
            mul = sum(word[z ^ (x & y)] != word[z] ^ (word[x] & word[y])
                      for x, y, z in product(range(count), repeat=3))
        if 64*mul < count**3:
            out.append(w)
    assert set(out) == {ev(i, n) for i in range(n)}
    return out


def check_relations():
    end, pair = candidate_tables(2), candidate_tables(4)
    perfect = 0
    for f, g, h, r in product(end, end, pair, range(16)):
        w = f + (g << 4) + (h << 8)
        rejections = 0
        for s, z in product(range(4), range(16)):
            for j in range(3):
                out = reference(w, r, 3, j, s, 0, 0, s, 0, 0, z, 0, 0)
                rejections += out[4] == "false"
        i = 2*decode(f)+decode(g)
        if not ((r >> i) & 1):
            assert 768*rejections >= 12*4*16
        if h == ev(i, 4) and ((r >> i) & 1):
            assert rejections == 0
            perfect += 1
    assert perfect == 32


def main():
    check_relations()
    rng = Random(933)
    cases = []
    for row, col, r, i in product(range(4), range(3), range(16), range(4)):
        w = rng.randrange(1 << 24)
        if i < 2:
            j = rng.randrange(2)
            w = ev(i, 2) + (ev(j, 2) << 4) + (ev(2*i+j, 4) << 8)
            if i:
                w ^= 1 << rng.randrange(24)
        masks = [rng.randrange(4) for _ in range(6)] + [rng.randrange(16) for _ in range(3)]
        cases.append([w, r, row, col] + masks)
    data = "".join(" ".join(map(str, c))+"\n" for c in cases)
    result = run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                  "--run", "TableCheck.lean"], input=data, text=True, stdout=-1, check=True,
                 cwd=Path(__file__).resolve().parent)
    rows = result.stdout.splitlines()
    assert len(rows) == len(cases)
    for c, row in zip(cases, rows):
        expected = list(map(str, reference(*c)))
        assert row.split() == expected, (c, row, expected)
    print("All 16 relations, 65536 private tables screened,", len(rows), "Lean query comparisons")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
