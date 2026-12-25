"""Independent arithmetic implementation of the recursive port permutation."""
from pathlib import Path
from random import Random
from subprocess import run

Q = 449
BASE = Q**8
D = Q**4


def slide(y, s, sign):
    a, t = divmod(s, Q)
    total = 0
    for j in range(8):
        y, v = divmod(y, Q)
        total += (v+sign*t*a**j) % Q * Q**j
    return total


def rotate(depth, vertex, port, inverse):
    if depth == 0:
        assert vertex == 0
        return vertex, port
    x, y = divmod(vertex, BASE)
    i, j = divmod(port, Q**2)
    sign = -1 if inverse else 1
    y = slide(y, j if inverse else i, sign)
    a, b = divmod(y, D)
    if inverse:
        x, b = rotate(depth-1, x, b, True)
        x, a = rotate(depth-1, x, a, True)
    else:
        x, a = rotate(depth-1, x, a, False)
        x, b = rotate(depth-1, x, b, False)
    y = slide(a*D+b, i if inverse else j, sign)
    return x*BASE+y, port


def ceiling(n):
    depth, m = 0, 1
    while m < n:
        m *= BASE
        depth += 1
    return depth, m


def query(n, vertex, port, inverse):
    depth, m = ceiling(n)
    tag, d = divmod(port, D)
    x = tag*n+vertex
    if x >= m:
        return vertex, port
    y, r = rotate(depth, x, d, inverse)
    name, v = divmod(y, n)
    return v, name*D+r


def main():
    rng = Random(8937)
    tests = []
    for n in [1, 2, 3, 447, 449, 511, BASE-1, BASE, BASE+1, BASE**2, BASE**2+1,
              BASE**3-12, BASE**3, BASE**4]:
        _, m = ceiling(n)
        tests += [(n, 0, 0), (n, n-1, BASE*D-1)]
        for _ in range(24):
            tag, v = divmod(rng.randrange(m), n)
            tests.append((n, v, tag*D+rng.randrange(D)))
        if n*BASE > m:
            for z in (m, n*BASE-1):
                tag, v = divmod(z, n)
                tests.append((n, v, tag*D+rng.randrange(D)))
    data = "".join(f"{n} {x} {d}\n" for n, x, d in tests)
    out = run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
               "--run", "ExpanderCheck.lean"], input=data, stdout=-1, text=True, check=True,
              cwd=Path(__file__).resolve().parent)
    lines = out.stdout.splitlines()
    assert len(lines) == len(tests)
    for case, row in zip(tests, lines):
        n, x, d = case
        fw = query(*case, False)
        bw = query(*case, True)
        got = tuple(map(int, row.split()))
        assert fw+bw == got, (case, fw+bw, got)
        assert query(n, *fw, True) == (x, d)
        assert query(n, *bw, False) == (x, d)
    print(len(tests), "forward and inverse queries verified at 14 orders, depths 0 through 4")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
