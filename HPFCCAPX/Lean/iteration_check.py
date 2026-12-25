"""Independent numbering, rate and size checks for the Lean iteration."""
from fractions import Fraction
from pathlib import Path
from subprocess import run


def main():
    data = run(["lake", "env", "lean", "-M3500", "-DautoImplicit=false",
                "-DwarningAsError=true", "--run", "IterateCheck.lean"],
               text=True, stdout=-1, cwd=Path(__file__).resolve().parent)
    if data.returncode:
        raise ValueError(data.stdout)
    seen, rates = set(), set()
    for row in data.stdout.splitlines():
        if row.startswith("a "):
            t, m, k, n, d = map(int, row.split()[1:])
            assert k == (m-1).bit_length()
            a = Fraction(1, m)
            for _ in range(k):
                a = min(2*a, Fraction(1, t))
            assert a == Fraction(n, d) and a >= Fraction(1, t)
            for growth in (1, 2, 3, 8, 9, 2**20-1, 2**20+1):
                assert growth**k <= (2*m)**(growth-1).bit_length()
            rates.add((t, m))
        else:
            scale, index, encoded, bits = row.split()
            t, k = int(scale), int(index)
            assert k == int(encoded)
            # Length j begins after 1+2+...+2^(j-1) positions.
            want = ''.join(str((k >> (2**j-1+p)) & 1) for j in range(t)
                           for p in range(2**j))
            assert bits == want
            seen.add((t, k))
    assert seen == {(t, k) for t in range(1, 4) for k in range(2**(2**t-1))}
    assert rates == {(t, m) for t in (1, 2, 3, 17, 32, 1000) for m in range(1, 260)}
    print(f"Checked {len(seen)} reports, {len(rates)} rates and {7*len(rates)} size bounds.")


if __name__ == "__main__":
    main()
