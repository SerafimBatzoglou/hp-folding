"""Arithmetic checks for the explicit FCC packet fields and the reduced columns."""
from functools import cache
from pathlib import Path
from subprocess import run


def seed(n):
    return 1 if n == 0 else 1 << (2**(n-1)-1)


@cache
def mul(n, x, y):
    if n == 0:
        return x & y
    # A pair is the high half (scalar) followed by the low half (root coefficient).
    q = 2**(2**(n-1))
    a, b = divmod(x, q)
    d, e = divmod(y, q)
    bd = mul(n-1, b, e)
    ad = mul(n-1, a, d)
    cross = mul(n-1, a ^ b, d ^ e) ^ ad ^ bd
    return (ad ^ bd)*q + (cross ^ mul(n-1, seed(n-1), bd))


def unity(n):
    return 1 << (2**n-1)


def product(n, a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i+j] ^= mul(n, u, v)
    return out


def mod_poly(n, k):
    # Starting with X+c, replace each X^i by X^(d-i) * (X²+1)^i.
    one = unity(n)
    m = [seed(n), one]
    for _ in range(k):
        d = len(m)-1
        out = [0]*(2*d+1)
        base = [one]
        for i, x in enumerate(m):
            for j, c in enumerate(base):
                out[d-i+j] ^= mul(n, c, x)
            base = product(n, base, [one, 0, one])
        m = out
    return m


def square_mod(n, v, m):
    v = product(n, v, v)
    while len(v) >= len(m):
        lead = v[-1]
        for i, x in enumerate(m):
            v[len(v)-len(m)+i] ^= mul(n, lead, x)
        assert v.pop() == 0
    return v

def check(text):
    rows = polys = cols = 0
    for line in text.splitlines():
        tag, *data = line.split()
        if tag == "L":
            n, mark = map(int, data)
            assert seed(n) == mark
            one = unity(n)
            for x in range(2**(2**n)):
                assert mul(n, x, x) != one ^ mul(n, mark, x)
        elif tag == "A":
            x, y, z, w, inv = map(int, data)
            assert z == x ^ y and w == mul(n, x, y)
            assert (inv == 0 if x == 0 else mul(n, x, inv) == one)
            rows += 1
        elif tag == "M":
            k = int(data[0])
            m = mod_poly(n, k)
            assert m == list(map(int, data[1].split(",")))
            polys += 1
        else:
            assert tag == "P"
            i, y, out = map(int, data[:3])
            v = [one*((i*7919+23 >> j) & 1) for j in range(2**k)]
            for _ in range(i+1):
                v = square_mod(n, v, m)
            assert v == list(map(int, data[3].split(",")))
            got, power = 0, one
            for z in v:
                got ^= mul(n, z, power)
                power = mul(n, y, power)
            assert got == out
            cols += 1
    assert (rows, polys, cols) == (4372, 20, 200)
    print(f"Checked {rows} arithmetic rows, {polys} moduli and {cols} columns.")


if __name__ == "__main__":
    result = run(["lake", "env", "lean", "-M3500", "-DautoImplicit=false",
                  "-DwarningAsError=true", "--run", "TowerCheck.lean"],
                 text=True, cwd=Path(__file__).resolve().parent, stdout=-1, check=True)
    check(result.stdout)
