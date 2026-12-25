"""Check the emitted binary data independently of the homogeneous formula.

Recover coordinates in a power basis by elimination over GF(2).
For each input this checks the low-degree representative at all emitted
points, including zero. Also check the concatenated witness bit order.
"""
from functools import cache
from itertools import combinations
import sys


@cache
def mul(w, x, y):
    """Use w binary coordinates in the iterated quadratic extension."""
    if w == 1:
        return x & y
    h = w // 2
    c = 1 if h == 1 else 1 << (h//2)
    b, a = divmod(x, 1 << h)
    d, e = divmod(y, 1 << h)
    bd = mul(h, b, d)
    low = mul(h, a, e) ^ bd
    high = mul(h, a, d) ^ mul(h, b, e) ^ mul(h, c, bd)
    return low | (high << h)


@cache
def columns(t, n):
    w = n*t
    root = 1 << (w//2)
    pivots = {}
    power = 1
    for j in range(n):
        for b in range(t):
            val, coeff = mul(w, power, 1 << b), 1 << (j*t+b)
            while val:
                i = val.bit_length()-1
                if i not in pivots:
                    pivots[i] = val, coeff
                    break
                v, u = pivots[i]
                val ^= v
                coeff ^= u
            assert val, "dependent powers of the tower generator"
        power = mul(w, power, root)
    assert len(pivots) == w
    return pivots


def coords(t, n, z):
    pivots = columns(t, n)
    coeff = 0
    while z:
        v, u = pivots[z.bit_length()-1]
        z ^= v
        coeff ^= u
    return [(coeff >> (i*t)) % (1 << t) for i in range(n)]


def evaluate(t, a, coefficients):
    y = 0
    for v in reversed(coefficients):
        y = mul(t, a, y) ^ v
    return y


def check_code(t, n, k, mask, a, line):
    z = sum(((mask >> i) & 1) << (i*t) for i in range(n))
    digits = [a]
    for _ in range(k):
        digits.append(evaluate(t, a, coords(t, n, z)))
        z = mul(t*n, z, z)
    out = "".join(f"{v:0{t}b}"[::-1] for v in digits) + "000"
    assert out == line, (t, n, k, mask, a, out, line)


def check_word(d, m, actual):
    t = 1
    while 2**t < 4*d:
        t *= 2
    coeffs = [(m >> j) & 1 for j in range(d)]
    expected = []
    for a in range(2**t):
        v = evaluate(t, a, coeffs)
        expected.extend(str((v & i).bit_count() % 2) for i in range(2**t))
    assert "".join(expected) == actual, (d, m)


def main():
    tables = {(2, 2, 2): 4, (4, 4, 2): 16, (8, 4, 3): 4}
    pending = {(*shape, x, a) for shape, q in tables.items()
               for x in range(2**shape[1]) for a in range(q)}
    words = {(d, m) for d in (1, 2, 3) for m in range(2**d)}
    images = {}
    for line in sys.stdin:
        kind, *args, text = line.split()
        row = tuple(map(int, args))
        if kind == "code":
            pending.remove(row)
            check_code(*row, text)
            t, n, k, x, _ = row
            images.setdefault((t, n, k, x), set()).add(text)
        else:
            assert kind == "word"
            words.remove(row)
            check_word(*row, text)
    assert not pending and not words

    checked = 0
    for t, n, k in tables:
        if tables[t, n, k] != 2**t:
            continue
        for count in range(1, 2**k+1):
            for subset in combinations(range(2**n), count):
                labels = set().union(*(images[t, n, k, x] for x in subset))
                assert len(labels) >= count * (2**t-k*(n-1))
                checked += 1
    print(f"336 evaluated symbols, 14 concatenated witness words, {checked} image inequalities")


if __name__ == "__main__":
    main()
