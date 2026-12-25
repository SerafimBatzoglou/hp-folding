"""Interpret dumped source compiler gates and compare with direct tape movement and padding."""
from itertools import product
from pathlib import Path
from subprocess import run


def signals(row):
    return [int(s == y) for s in row for y in range(3)]


def unpack(w):
    return w[:max([i for i, x in enumerate(w) if x] + [0])]


def update(m, row):
    z = list(row)
    if m == 5:
        m = [6, 1, 2][z[1]]
    if m == 1:
        return [z[0], z[0], z[1]]
    if m == 2:
        return [z[1], z[2], z[0]]
    if m > 2:
        z[1] = {3: 2, 4: 0, 6: 1}[m]
    return z


def cases(name, m):
    if name == 'layer':
        for row in product(range(3), repeat=3):
            yield signals(row), signals(update(m, row))
    if name == 'initial':
        for w in product((0, 1), repeat=6):
            data = [1, 1, 1, 0, 0] + list(unpack(w))
            yield w, signals([0]*10 + [i+1 for i in data] + [0]*(11-len(data)))
    if name == 'whole':
        for w in product((0, 1), repeat=3):
            a = list(unpack(w))
            yield w, a+[0]*(5-len(a))


def main():
    proc = run(["lake", "env", "lean", "-M3500", "-DautoImplicit=false",
                "-DwarningAsError=true", "--run", "SourceCheck.lean"],
               cwd=Path(__file__).resolve().parent, text=True, stdout=-1)
    if proc.returncode:
        raise RuntimeError(proc.stdout[-1600:])
    check(proc.stdout)


def check(output):
    lines = iter(output.splitlines())
    seen = set()
    count = size = 0
    for header in lines:
        name, m, t, n, k = header.split()
        m, t, n, k = map(int, (m, t, n, k))
        assert (name, m) not in seen
        seen.add((name, m))
        gates = [list(map(int, next(lines).split())) for _ in range(n)]
        pins = [int(next(lines)) for _ in range(k)]
        assert all(0 <= j < n+t for j in pins)
        if name == 'layer':
            # Radius 1 and three labels. Each update emits one block per pin.
            assert n == 9*25
            assert pins == [t+(j+1)*25-1 for j in range(9)]
        elif name == 'initial':
            # Radius 10, six delimiter tests per label.
            assert n == 21*3 + 6*3*13
        else:
            # Three variable input bits, radius 5, one transition, five readouts.
            assert n == 11*3 + 3*3*7 + 11*3*25 + 5*7
            assert pins == [t+n-1-(4-j)*7 for j in range(5)]
        size += n
        for w, expected in cases(name, m):
            assert len(w) == t
            state = list(w)
            for l, r, op in gates:
                assert min(l, r) >= 0 and max(l, r) < len(state) and 0 <= op < 16
                state.append((op >> (2*state[l] + state[r])) & 1)
            got = [state[j] for j in pins]
            assert got == expected, (name, m, w, got, expected)
            count += 1
    assert seen == {('layer', i) for i in range(6)} | {('initial', 0), ('whole', 2)}
    assert count == 234
    print(f"Checked {size} gates across {len(seen)} circuits on {count} inputs.")


if __name__ == "__main__":
    main()
