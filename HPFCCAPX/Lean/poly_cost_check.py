"""Compare coefficient tapes and packet serialization with direct polynomial arithmetic."""
from itertools import zip_longest
from pathlib import Path
from subprocess import run

from tower_check import mod_poly, mul, product, square_mod, unity


def data(v):
    return "".join("1"*x + "0" for x in [len(v), *v])


def check(text):
    tapes = packets = 0
    for line in text.splitlines():
        tag, nn, ii, jj, *expected = line.split()
        n, i, j = map(int, (nn, ii, jj))
        b = 2**n
        q = 2**b
        if tag == "T":
            def seq(m, z):
                return [((z+3*t)*(z+t+2)) % q for t in range(m)]

            x, y = seq(i, j), seq(j, 7*i+3)
            plus = [u ^ v for u, v in zip_longest(x, y, fillvalue=0)]
            # Horner shifts leave j zeros when the left factor is empty.
            times = product(n, x, y) if i and j else [0]*j
            assert expected == [data(plus), data(times)], line
            tapes += 2
        else:
            assert tag == "B"
            k, sample = i, j
            m = mod_poly(n, k)
            v = [unity(n)*((317*sample >> t) & 1) for t in range(2**k)]
            z = (11*sample+7) % q
            vals = [z]
            for _ in range(5):
                total, power = 0, unity(n)
                for c in v:
                    total ^= mul(n, power, c)
                    power = mul(n, power, z)
                vals.append(total)
                v = square_mod(n, v, m)
            bits = "".join(format(x, f"0{b}b")[::-1] for x in vals)
            assert expected == [bits + "000"], line
            packets += 1
    assert (tapes, packets) == (392, 192)
    print(f"Checked {tapes} coefficient tapes and {packets} padded packets.")


if __name__ == "__main__":
    result = run(["lake", "env", "lean", "-M3500", "-DautoImplicit=false",
                  "-DwarningAsError=true", "--run", "PolyCostCheck.lean"],
                 text=True, cwd=Path(__file__).resolve().parent, stdout=-1, check=True)
    check(result.stdout)
