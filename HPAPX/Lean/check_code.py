"""Independently exercise polynomial image counts and interpolation over GF(16)."""
from itertools import combinations, product
from functools import reduce


def multiply(a, b):
    # GF(2)[x] / (x^4 + x + 1).
    z = 0
    while b:
        if b & 1:
            z ^= a
        a <<= 1
        if a & 16:
            a ^= 0b10011
        b >>= 1
    return z


FIELD = range(16)
TABLE = [[multiply(x, y) for y in FIELD] for x in FIELD]
INV = [0] + [TABLE[x].index(1) for x in range(1, 16)]


def remainder(p, modulus):
    assert modulus[-1] == 1
    v = list(p)
    d = len(modulus) - 1
    for i in reversed(range(d, len(v))):
        for j, coeff in enumerate(modulus):
            v[i - d + j] ^= TABLE[v[i]][coeff]
        assert v[i] == 0
    return v[:d]


def irreducible(p):
    for d in range(1, (len(p) - 1) // 2 + 1):
        for low in product(FIELD, repeat=d):
            if not any(remainder(p, low + (1,))):
                return False
    return True


def evaluate(p, y):
    z = 0
    for c in reversed(p):
        z = TABLE[z][y] ^ c
    return z


def encode(v, modulus, k):
    u = len(modulus) - 1
    p = [(v >> i) & 1 for i in range(u)]
    powers = []
    for _ in range(k):
        powers.append(p)
        square = [0] * (2*u - 1)
        square[::2] = [TABLE[x][x] for x in p]
        p = remainder(square, modulus)
    return {(y, *(evaluate(w, y) for w in powers)) for y in FIELD}


def row(symbol, a, b):
    y, *z = symbol
    values = []
    for j in range(a):
        term = reduce(multiply, (x for i, x in enumerate(z) if j >> i & 1), 1)
        for _ in range(b):
            values.append(term)
            term = TABLE[term][y]
    return values


def rank(rows):
    pivots = {}
    for v in rows:
        for i in range(len(v)):
            x = v[i]
            if x:
                if i not in pivots:
                    pivots[i] = [TABLE[INV[x]][t] for t in v]
                    break
                v = [t ^ TABLE[x][u] for t, u in zip(v, pivots[i], strict=True)]
    return len(pivots)


def check(modulus, k):
    assert irreducible(modulus)
    u = len(modulus) - 1
    amax = min(2**u, 2**k)
    b = 16 - k*(u - 1)
    assert b > 0
    outputs = [encode(x, modulus, k) for x in range(2**u)]
    count = collisions = tested = 0
    for a in range(amax + 1):
        worst = None
        for indices in combinations(range(2**u), a):
            image = set().union(*(outputs[i] for i in indices))
            assert len(image) >= a*b
            count += 1
            collisions += len(image) < 16*a
            if worst is None or len(image) < len(worst):
                worst = image
        # Check full column rank on a smallest image at each input size.
        assert rank(row(sym, a, b) for sym in worst) == a*b
        tested += 1
    # Removing the port destroys the claimed bound even on a singleton.
    assert len({s[1:] for s in outputs[0]}) < b
    return count, collisions, tested


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cubic = (1, 1, 0, 1)
    quartic = next(p + (1,) for p in product(range(1, 16), FIELD, FIELD, FIELD)
                   if irreducible(p + (1,)))
    results = [check(p, k) for p, k in ((cubic, 2), (cubic, 3), (quartic, 3), (quartic, 4))]
    sets, collisions, ranks = map(sum, zip(*results, strict=True))
    assert 0 < collisions < sets
    print(sets, "input sets,", collisions, "with collisions,", ranks, "rank checks")


if __name__ == "__main__":
    main()
