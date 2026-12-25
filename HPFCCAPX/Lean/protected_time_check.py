"""Independent integer, field and comparator packet checks against Lean."""
from collections import Counter
from fractions import Fraction
from math import ceil, floor, isqrt
from pathlib import Path
import subprocess


def unary(n):
    return "1" * n + "0"


def query(m, v, mode, i):
    factor = Fraction(3, 2) ** i
    target = ceil(v * factor) if mode else floor(v / factor)
    t, n = m + 1, m + 3
    left = [m, t] + list(range(t + 1, t + 1 + m)) + [t + 1 + m]
    right = [m, t] + list(range(m)) + [t]
    tables = ["0001", "1111"]
    for j in range(m):
        ref = target >> j & 1
        # An already successful comparison gives the low bit of
        # the two-bit operand on the greater side of a >= test.
        def accepts(prev, digit):
            high, low = (digit, ref) if mode else (ref, digit)
            return int(2 * high + prev >= 2 * low + 1)
        tables.append("".join(str(accepts(k >> 1, k & 1)) for k in range(4)))
    tables.append("0001" if target < 2**m else ("0000" if mode else "0101"))
    return "".join(map(unary, [t, n] + left + right)) + "".join(tables) + unary(t + n - 1)


def expected():
    for t in [0, 1, 2, 3, 4, 5, 8, 9, 15, 16, 17, 31, 32, 33, 64, 65, 127, 128, 129]:
        width = (max(1, t) - 1).bit_length() + 2
        size = 1 << width
        p = next(x for x in range(size // 2 + 1, size + 1)
                 if all(x % j for j in range(2, isqrt(x) + 1)))
        yield "field", t, p, width, size**2
        if t <= 5:
            for x in range(p):
                for i in range(t):
                    yield "step", t, x, i, pow(x, i, p)
                for j in range(size**2):
                    block, mask = divmod(j, size)
                    bit = (x & mask).bit_count() % 2 if block < p else 0
                    yield "mask", t, x, j, block % p, bit
    for m in [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 64, 129]:
        values = range(2**m) if m <= 6 else [0, 1, 2**(m-1)-1, 2**(m-1), 2**m-1, 2**m//3]
        for v in values:
            for a, b, c in [(1, 1, 0), (3, 2, 1), (2, 3, 0), (101, 97, 96), (7**9, 5**9, 5**9-1)]:
                q = (a*v+c)//b
                high = [0]
                for k in reversed(range(m)):
                    high.append((2*high[-1]+(v >> k & 1)) % (2*b))
                carry = c
                for k in range(m+1):
                    yield "digit", m, v, a, b, c, k, carry, high[m-k], q >> k & 1
                    carry = (carry + a*(v >> k & 1))//2
            if m <= 6:
                for mode in (1, 0):
                    for i in [0, 1, 3, 8]:
                        yield "query", m, v, mode, i, query(m, v, mode, i)


if __name__ == "__main__":
    output = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "ProtectedTimeCheck.lean"],
        cwd=Path(__file__).parent, text=True,
    )
    counts = Counter()
    for line, row in zip(output.splitlines(), expected(), strict=True):
        if line != " ".join(map(str, row)):
            raise ValueError((line, row))
        counts[row[0]] += 1
    print(sum(counts.values()), dict(counts))
