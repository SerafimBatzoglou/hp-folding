"""Compare Lean's unreduced pair algorithm with independent Fraction interpolation."""
from fractions import Fraction as F
from pathlib import Path
from subprocess import run


def reference(x, inverse):
    def edge(i):
        s, t = (F(4), F(1, 2)) if i == 0 else (F(2, 2**i), F(1, 4**i))
        return (t, s) if inverse else (s, t)

    u, v = edge(0)
    if x > u:
        return (x-u)+v, 0
    i = 0
    while True:
        l, m = edge(i+1)
        if l < x:
            return (v*(x-l)+m*(u-x))/(u-l), i
        i += 1
        u, v = l, m


def main():
    proc = run(["lake", "env", "lean", "-M3500", "-DautoImplicit=false",
                "-DwarningAsError=true", "--run", "EffectiveCheck.lean"],
               cwd=Path(__file__).resolve().parent, text=True, stdout=-1)
    if proc.returncode:
        raise RuntimeError(proc.stdout[-1600:])
    checked = set()
    for row in proc.stdout.splitlines():
        a, b, p, q, r, s, j, k = map(int, row.split())
        assert (a, b) not in checked and q > 0 and s > 0
        checked.add((a, b))
        x = F(a, b)
        y, i = reference(x, False)
        assert y == F(p, q) and j == max(0, i-1)
        assert reference(x, True) == (F(r, s), k)
        assert reference(F(p, q), True)[0] == reference(F(r, s), False)[0] == x
    assert len(checked) == 1200
    print(f"Checked {2*len(checked)} conversions and {2*len(checked)} indices.")


if __name__ == "__main__":
    main()
