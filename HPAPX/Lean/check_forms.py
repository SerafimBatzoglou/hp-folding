"""Compare the Lean bit recursion with power-basis elimination and direct homogeneous sums."""
from itertools import product
import sys

from check_tower_codes import check_code, coords, mul
from check_tower_path import symbol


def rows():
    for t, n, k, limit in [(2, 2, 2, 4), (4, 4, 2, 16), (8, 4, 3, 4)]:
        for x, a in product(range(2**n), range(limit)):
            yield "code", (t, n, k, x, a)
    for t in (1, 2, 4):
        for n in (1, 2, 4, 8):
            if n*t <= 8:
                for v, r, s in product(range(2**(n*t)), range(2**t), range(2**t)):
                    yield "form", (t, n, v, r, s)
    for t in (2, 4, 8):
        q, m = 2**t, 2**(8*t)
        args = [0, 1, q//2, q-1]
        for v, r, s in product([0, 1, m//2, m//3, m//7, m-1], args, args):
            yield "form", (t, 8, v, r, s)


def direct(t, n, z, r, s):
    # In the power basis use sum a_j r^j s^(n-1-j), including s=0.
    powers = [1]
    for _ in range(n-1):
        powers.append(mul(t, powers[-1], s))
    acc, a = 0, 1
    for c, b in zip(coords(t, n, z), reversed(powers), strict=True):
        acc ^= mul(t, c, mul(t, a, b))
        a = mul(t, a, r)
    return f"{acc:0{t}b}"[::-1]


def check(line, kind, row):
    tag, *args, out = line.split()
    if tag != kind or row != tuple(map(int, args)):
        raise ValueError((kind, row, line))
    if tag == "code":
        check_code(*row, out)
        expected = symbol(*row)
    else:
        expected = direct(*row)
    if expected != out:
        raise ValueError(("wrong bits", row, expected, out))


def main(lines):
    if not __debug__:
        raise RuntimeError("enable assertions for the power-basis symbol check")
    seen = forms = zero_s = codes = rejects = 0
    for (kind, row), line in zip(rows(), lines, strict=True):
        check(line, kind, row)
        seen += 1
        if kind == "code":
            codes += 1
            targets = [0, row[0], -1] if codes == 2 else []
        else:
            forms += 1
            zero_s += row[-1] == 0
            targets = [0] if forms in (1, 817, 65536) else []
        for idx in targets:
            prefix, out = line.strip().rsplit(" ", 1)
            bad = list(out)
            bad[idx] = str(1 - int(bad[idx]))
            try:
                check(prefix + " " + "".join(bad), kind, row)
            except (AssertionError, ValueError):
                rejects += 1
            else:
                raise RuntimeError(("accepted mutation", kind, row, idx))
    if rejects != 6 or not seen:
        raise RuntimeError("incomplete mutation checks")
    print(f"{codes} full symbols and {forms} homogeneous evaluations match, "
          f"including {zero_s} at s=0. Detected {rejects} corruptions.")


if __name__ == "__main__":
    main(sys.stdin)
