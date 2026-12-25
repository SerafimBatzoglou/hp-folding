"""Test selection and invertible interpolation, using finite rational reference arithmetic."""
from fractions import Fraction as F
from pathlib import Path
from subprocess import run


def interp(x):
    if x > 4:
        return F(1, 2) + x - 4
    high, top = F(4), F(1, 2)
    low, bottom = F(1), F(1, 4)
    while x < low:
        high, top = low, bottom
        low, bottom = low/2, bottom/4
    return (bottom*(high-x) + top*(x-low))/(high-low)


def check(data):
    pairs = choices = 0
    for line in data.splitlines():
        tag, *vals = line.split()
        if tag == "R":
            a, b, m, n, p, q = map(int, vals)
            assert F(a, b) == F(p, q) and F(m, n) == interp(F(a, b))
            pairs += 1
        else:
            assert tag == "S"
            d, v, a, result, mask = map(int, vals)
            assert result == (max if d else min)(v, a, 39-a)
            for j in range(14):
                yes = a*4**j >= v*5**j if d else a*5**j <= v*4**j
                assert ((mask >> j) & 1) == yes
            choices += 1
    assert (pairs, choices) == (910, 480)
    return pairs, choices


def thresholds():
    count = 0
    for num, den in [(5, 4), (7, 6), (3, 2), (2, 1)]:
        for d in (False, True):
            best = max if d else min
            for v in range(26):
                for y in range(26):
                    if not (y <= 4*v if d else v <= 4*y):
                        continue
                    # Include every integer between the baseline and optimum.
                    # Supply the weakest feasible witness at each prefix index.
                    z = v
                    opt = best(v, y)
                    for i in range(5*den):
                        floor, rem = divmod(v*num**i, den**i)
                        x = floor + bool(rem) if d else (v*den**i)//num**i
                        if best(x, opt) != opt:
                            break
                        z = best(z, x)
                    assert (opt*den <= z*num if d else z*den <= opt*num)
                    count += 1
    return count


if __name__ == "__main__":
    result = run(["lake", "env", "lean", "-M3500", "-DautoImplicit=false",
                  "-DwarningAsError=true", "--run", "ThresholdCheck.lean"],
                 text=True, cwd=Path(__file__).resolve().parent, stdout=-1, check=True)
    r, c = check(result.stdout)
    print(f"Checked {r} maps, {c} choices, {14*c} comparisons and {thresholds()} transfers.")
