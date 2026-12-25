"""Independent truth-table, chain and optimal-flag checks."""
from pathlib import Path
from subprocess import run


def bits(value, width):
    return [(value >> j) & 1 for j in range(width)]


def instances():
    for t in range(4):
        yield (0, t & 1, t >> 1)
    yield (1, 0, 3, 1, 1)
    yield (1, 1, 2, 3, 3)
    yield (2, 6, 9, 0, 1, 0, 1)
    yield (2, 13, 11, 2, 2, 2, 3)
    yield (3, 0b10010110, 0, 2, 0, 2, 1, 2, 3)
    yield (3, 0b10000000, 0b11111110, 0, 1, 2, 1, 2, 3)
    yield (4, 48260, 1234, 0, 1, 2, 3, 3, 2, 1, 1)
    yield (5, 0x87798125, 0x7000ff20, 0, 3, 2, 3, 0, 1, 0, 2, 3, 2)


def chains(xs):
    w = xs[0]
    for i in range(2):
        names = xs[3+w*i:3+w*(i+1)]
        for p in range(1 << w):
            t = (xs[i+1] >> p) & 1
            z = 4+(i*(1 << w)+p)*(w+1)
            rows = [(2*z+1,)*3, (2*(z+w)+t, 2*(z+w), 2*(z+w))]
            rows += [(2*(z+j), 2*x+1-((p >> j) & 1), 2*(z+j+1)+1)
                     for j, x in enumerate(names)]
            yield names, p, t, z, rows


def score(rows, a):
    return sum(all(a[x//2] != x % 2 for x in row) for row in rows)


def main():
    batch = list(instances())
    data = "".join(" ".join(map(str, xs))+"\n" for xs in batch)
    out = run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
               "--run", "TestCheck.lean"], input=data, stdout=-1, text=True, check=True,
              cwd=Path(__file__).resolve().parent)
    lines = iter(out.stdout.splitlines())
    for mask in range(64):
        syms = [(mask >> (2*j)) % 4 for j in range(3)]
        a = [s if s <= j else 0 for j, s in enumerate(syms)]
        encoded = "".join(str(t) for s in a for t in bits(s, 2))
        bad = sum(a[i]+a[2] != i for i in range(3))
        assert next(lines).split() == [*map(str, a), encoded, str(bad)]
    flags = nrows = 0
    for xs in batch:
        w = xs[0]
        rows = [r for *_, chain in chains(xs) for r in chain]
        assert len(rows) == 2*(1 << w)*(w+2)
        assert rows == [tuple(map(int, next(lines).split())) for _ in rows]
        nrows += len(rows)
        for mask in range(16):
            a = bits(mask, 4)
            b, original, fv, fc = next(lines).split()
            assert list(map(int, original)) == a
            extension, cnt = a.copy(), 0
            for names, p, t, z, chain in chains(xs):
                q = sum(a[x] << j for j, x in enumerate(names))
                assert len(extension) == z
                extension.extend(int((p ^ q) % (1 << j) == 0) for j in range(w+1))
                cost = int(q == p and not t)
                cnt += cost
                assert min(score(chain, extension[:z]+bits(f, w+1))
                           for f in range(1 << (w+1))) == cost
                flags += 1 << (w+1)
            assert list(map(int, b)) == extension
            assert int(fv) == int(fc) == cnt == score(rows, extension)
    assert next(lines, None) is None
    print(len(batch), "systems,", nrows, "clauses,", 16*len(batch),
          "source assignments,", flags, "private flag assignments and 64 alphabet encodings")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
