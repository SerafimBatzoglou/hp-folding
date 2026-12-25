"""Check Lean's actual circuit graphs against independent Boolean and field arithmetic."""
from pathlib import Path
from subprocess import run


def parity(x):
    return x.bit_count() % 2


def code(bits, p, side):
    message = [sum(b*x**i for i, b in enumerate(bits)) % p for x in range(p)]
    return [parity(y & j) for y in message + [0]*(side-p) for j in range(side)]


def expected(which, t, p, k, side):
    bits = [(k >> i) & 1 for i in range(t)]
    if which == 0:
        gates = []
    elif which in (1, 2):
        gates = [bits[0] ^ bits[1]]
        gates.append(1-gates[0] if which == 1 else 0)
    else:
        gates = [int(not bits[2] or bits[1])]
        gates.append(gates[0] & bits[0])
    cells = []
    for x in range(p):
        current = 0
        for i in range(t+1):
            cells.extend(int(z == current) for z in range(p))
            if i < t:
                current = (current + bits[i] * x**i) % p
    return (gates or bits)[-1], bits + gates + cells + code(bits, p, side)


def check(text):
    count = words = flips = queries = 0
    which = -1
    for line in text.splitlines():
        key, *vals = line.split()
        if key == "N":
            which += 1
            t, n, p, length, vertices, edges = map(int, vals)
            assert (t, n, p) == [(1, 0, 3), (2, 2, 5), (2, 2, 5), (3, 2, 11)][which]
            side = 4 << (t-1).bit_length()
            assert length == side**2
            wires = t + n + p*(t+1)*p + length
            rows = n+1 + p*p + p*t*p + length*p
            assert vertices == wires + rows + length and edges == (rows+length)*4
            assert vertices + edges <= 4000*(t+n+1)**3
            rules = []
            used = [[] for _ in range(wires)]
        elif key == "R":
            *addr, mask = map(int, vals)
            assert len(addr) == 4 and mask < 65536 and len(rules) < rows
            for j in set(addr):
                used[j].append(len(rules))
            rules.append((addr, mask))
            count += 1
        elif key == "W":
            k, ok, row = vals
            truth, a = expected(which, t, p, int(k), side)
            assert list(map(int, row)) == a and int(ok) == truth
            assert len(rules) == rows

            def holds(i):
                addr, mask = rules[i]
                pat = sum(a[j] << b for b, j in enumerate(addr))
                return (mask >> pat) & 1

            assert all(holds(i) for i in range(rows)) == bool(truth)
            words += 1
            if truth:
                # For this fixed witness every gate, residue and output is forced.
                for j in range(t, wires):
                    a[j] ^= 1
                    assert not all(holds(i) for i in used[j])
                    a[j] ^= 1
                    flips += 1
        elif key == "E":
            z, i, left, right, val = map(int, vals)
            r, slot = divmod(i, 4)
            addr, mask = rules[r] if r < rows else ([wires-length+(r-rows)]*4, 65535)
            assert (left, right) == (addr[slot], wires+r)
            x, y = divmod(z, 16)
            assert val == int((x & 1) == ((y >> slot) & 1) and ((mask >> y) & 1))
            queries += 1
        else:
            raise ValueError(line)
    assert (which, words, queries) == (3, 18, 1024)
    print(f"Checked {count} predicates, {words} messages, {flips} corruptions, {queries} edges.")


if __name__ == "__main__":
    result = run(["lake", "env", "lean", "-M3500", "-DautoImplicit=false",
                  "-DwarningAsError=true", "--run", "VerifierCheck.lean"],
                 text=True, cwd=Path(__file__).resolve().parent, stdout=-1, check=True)
    check(result.stdout)
