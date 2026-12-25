"""Independent small-field tests for the expansion and output encoding.

The examples use polynomial bases, XOR addition and monic division.
Run with Python 3.10 or later, with assertions enabled.
"""

from itertools import product


def times(a, b, q, modulus):
    z = 0
    while b:
        if b & 1:
            z ^= a
        b >>= 1
        a <<= 1
        if a & q:
            a ^= modulus
    return z


def check(bits, binary_modulus, u, k):
    q = 1 << bits
    field = range(q)
    mul = [[times(a, b, q, binary_modulus) for b in field] for a in field]
    for a in range(1, q):
        assert sorted(mul[a]) == list(field)

    def rem(a, p):
        assert p[-1] == 1
        out = list(a)
        while len(out) >= len(p):
            high = out.pop()
            for i, v in enumerate(reversed(p[:-1]), 1):
                out[-i] ^= mul[high][v]
        return tuple(out)

    # Verify irreducibility of X^u + X + 1 by trial division.
    p = (1, 1) + (0,) * (u-2) + (1,)
    for d in range(1, u//2 + 1):
        for f in product(field, repeat=d):
            assert any(rem(p, f + (1,)))

    def multiply(a, b):
        coeffs = [0] * (2*u-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                coeffs[i+j] ^= mul[x][y]
        return rem(coeffs, p)

    def evaluate(a, y):
        z = 0
        for c in reversed(a):
            z = mul[z][y] ^ c
        return z

    symbols = {}
    rows = []
    one = (1,) + (0,) * (u-1)
    for f in product((0, 1), repeat=u):
        columns = [f]
        for _ in range(1, k):
            columns.append(multiply(columns[-1], columns[-1]))
        direct = one
        for j in range(1 << k):
            mask = one
            for i, col in enumerate(columns):
                if j >> i & 1:
                    mask = multiply(mask, col)
            assert mask == direct
            direct = multiply(direct, f)
        row = 0
        for y in field:
            tup = (y,) + tuple(evaluate(c, y) for c in columns)
            packed = sum(v << (bits*i) for i, v in enumerate(tup))
            unpacked = tuple((packed >> (bits*i)) % q for i in range(k+1))
            assert unpacked == tup
            row |= 1 << symbols.setdefault(packed, len(symbols))
        assert row.bit_count() == q
        rows.append(row)

    bound = q - k*(u-1)
    assert bound > 1
    tests = collisions = 0
    unions = [0] * (1 << len(rows))
    for a in range(len(unions)):
        size = a.bit_count()
        if size > 1 << k:
            continue
        if a:
            unions[a] = unions[a & (a-1)] | rows[(a & -a).bit_length()-1]
        actual = unions[a].bit_count()
        assert actual >= size*bound
        tests += 1
        collisions += int(actual < size*q)
    # Omitting the point makes all ports of the zero input identical.
    broken = {tuple(evaluate((0,)*u, y) for _ in range(k)) for y in field}
    assert len(broken) < bound
    print(f"q={q}, u={u}, k={k}, subsets={tests}, with collisions={collisions}")
    return tests, collisions


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    cases = [(3, 0b1011, 2, 1), (3, 0b1011, 2, 2),
             (4, 0b10011, 3, 2), (4, 0b10011, 3, 3),
             (5, 0b100101, 4, 2), (5, 0b100101, 4, 4)]
    results = [check(*case) for case in cases]
    total, collisions = map(sum, zip(*results))
    assert collisions > 0
    print(f"{total} subsets, {collisions} with collisions, {len(cases)} negative controls")
