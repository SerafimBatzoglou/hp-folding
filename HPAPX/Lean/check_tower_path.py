"""Prototype the planned bit operations against the actual small Lean tower outputs."""
from itertools import product
import sys


def generator(w, z):
    # Unroll M( low, high ) = (high, low + M(high)) by swaps on nested suffixes.
    result = z & (1 << (w-1))
    size = 2
    while size <= w:
        h = size//2
        part = z >> (w-size)
        result ^= ((part >> h) | ((part % (1 << h)) << h)) << (w-size)
        size *= 2
    return result


def inverse(w, z):
    if w == 1:
        return z
    h = w//2
    high, low = divmod(z, 1 << h)
    return (low << h) | (high ^ generator(h, low))


def term(w, j, z):
    # Multiply by basis monomial j via the generators at its set bits.
    size = 2
    while j:
        if j % 2:
            mask = (1 << size)-1
            z = sum(generator(size, (z >> b) & mask) << b for b in range(0, w, size))
        size *= 2
        j //= 2
    return z


def mul(w, a, b):
    z = 0
    for j in range(w):
        if (a >> j) & 1:
            z ^= term(w, j, b)
    return z


def form(t, n, z, point):
    result = 0
    for j in range(n):
        v, r, s, factor, size = z, point, 1, 1, n
        while size > 1:
            half = size//2
            for _ in range(half-1):
                v = inverse(t*size, v)
            high, low = divmod(v, 1 << (half*t))
            take_high = j & half
            v = high if take_high else low
            factor = mul(t, factor, r if take_high else s)
            r, s = mul(t, r ^ s, r ^ s), mul(t, r, s)
            size = half
        result ^= mul(t, factor, v)
    return result


def symbol(t, n, k, x, p):
    z = sum(((x >> i) & 1) << (t*i) for i in range(n))
    out = [p]
    for _ in range(k):
        out.append(form(t, n, z, p))
        z = mul(t*n, z, z)
    return "".join(format(v, f"0{t}b")[::-1] for v in out)+"000"


def main(lines):
    samples = {(t, n, k, x, p) for t, n, k, lim in [(2, 2, 2, 4), (4, 4, 2, 16), (8, 4, 3, 4)]
               for x, p in product(range(1 << n), range(lim))}
    for line in lines:
        if line.startswith("word "):
            continue
        kind, *args, output = line.split()
        row = tuple(map(int, args))
        if kind != "code" or row not in samples or symbol(*row) != output:
            raise ValueError(("mismatch", row))
        samples.remove(row)
    if samples:
        raise ValueError("missing symbols")
    print("336 complete symbols agree with the path prototype")


def arithmetic(lines):
    stream = iter(lines)
    actions = products = 0
    for t in (1, 2, 4, 8):
        def text(x):
            return format(x, f"0{t}b")[::-1]

        for a in range(1 << t):
            if next(stream).split() != ["R", str(t), str(a), text(generator(t, a)), text(inverse(t, a))]:
                raise ValueError(("generator or inverse", t, a))
            actions += 2
            for b in (range(1 << t) if t <= 4 else (0, 255, 129, (37*a+19) % 256)):
                if next(stream).split() != ["M", str(t), str(a), str(b), text(mul(t, a, b))]:
                    raise ValueError(("product", t, a, b))
                products += 1
    if next(stream, None) is not None:
        raise ValueError("unexpected data")
    print(f"{actions} generator and inverse actions, {products} products match the prototype")


if __name__ == "__main__":
    if sys.argv[1:] == ["arithmetic"]:
        arithmetic(sys.stdin)
    elif sys.argv[1:]:
        raise ValueError("expected no option or arithmetic")
    else:
        main(sys.stdin)
