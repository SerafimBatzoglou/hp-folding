"""Audit the proposed explicit power-of-two modulus construction."""
from check_code import FIELD, INV, TABLE, evaluate, irreducible


def binary_product(a, b):
    p = 0
    while b:
        if b & 1:
            p ^= a
        a <<= 1
        b >>= 1
    return p


def binary_rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def coprime(a, b):
    while b:
        a, b = b, binary_rem(a, b)
    return a == 1


def binary_irreducible(p):
    # Degree is a power of two. Any proper divisor of the degree divides n/2.
    n = p.bit_length() - 1
    assert n > 0 and n & (n - 1) == 0
    x = binary_rem(2, p)
    y = x
    for i in range(1, n + 1):
        y = binary_rem(binary_product(y, y), p)
        if 2*i == n and not coprime(y ^ x, p):
            return False
    return y == x


def pair(h):
    a, b = 2, 1
    for _ in range(h):
        a, b = binary_product(a ^ b, a ^ b), binary_product(a, b)
    return a, b


def coefficients(a, b, c):
    return tuple(((a >> i) & 1) ^ (c if b >> i & 1 else 0) for i in range(a.bit_length()))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert not binary_irreducible(0b10101)
    for h in range(11):
        a, b = pair(h)
        assert a.bit_length() == 2**h + 1 and b.bit_length() == 2**h
        assert binary_irreducible(a ^ b)
    a, b = pair(2)
    roots = [c for c in FIELD if not evaluate(coefficients(a, b, 1), c)]
    assert len(roots) == 4
    obstruction = {TABLE[z][z] ^ z for z in FIELD}
    for c in roots:
        assert c not in obstruction and INV[c] not in obstruction
        for h in range(3):
            assert irreducible(coefficients(*pair(h), c))
    assert not irreducible(coefficients(*pair(1), 1))
    print("11 binary moduli through degree 1024, 4 roots and 12 moduli over GF(16)")


if __name__ == "__main__":
    main()
