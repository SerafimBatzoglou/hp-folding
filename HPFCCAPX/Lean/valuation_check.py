"""Compare actual generated circuits with exact integer comparisons, including overflow."""
from pathlib import Path
from subprocess import run


def check(data):
    seen = set()
    for row in data.splitlines():
        width, maximize, den, v, i, limit, mask = map(int, row.split())
        seen.add((width, maximize, den, v, i))
        a, b = (den+1)**i, den**i
        threshold = (v*a+b-1)//b if maximize else v*b//a
        assert threshold == limit
        for w in range(16):
            x, y, z, t = ((w >> j) & 1 for j in range(4))
            ok = (x ^ y) or not z
            value = (t + 2*(x ^ y) + 4*x + 8*z) if width else 0
            hit = value*b >= v*a if maximize else value*a <= v*b
            assert ((mask >> w) & 1) == (ok and hit), (row, w, value)
    assert len(seen) == 540
    print(f"Checked {len(seen)} threshold circuits on {len(seen)*16} inputs.")


if __name__ == "__main__":
    result = run(["lake", "env", "lean", "-M3500", "-DautoImplicit=false",
                  "-DwarningAsError=true", "--run", "ValuationCheck.lean"],
                 text=True, cwd=Path(__file__).resolve().parent, stdout=-1, check=True)
    check(result.stdout)
