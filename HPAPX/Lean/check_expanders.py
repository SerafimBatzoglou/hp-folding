"""Finite checks of individual steps of EXPANDERS.md. No spectral oracle."""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
from random import Random


def rank(dirs, q):
    a = [[pow(t, i, q) for i in range(len(dirs))] for t in dirs]
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return i
        a[i], a[pivot] = a[pivot], a[i]
        inv = pow(a[i][i], -1, q)
        for j in range(i+1, len(a)):
            mul = a[j][i]*inv
            a[j] = [(x-mul*y) % q for x, y in zip(a[j], a[i])]
    return len(a)


q = 257
assert all(q % i for i in range(2, isqrt(q)+1))
assert F(7, q) <= F(1, 32)
assert (2*F(1, 16)+3*F(1, 32))**2 <= F(1, 16)
assert 15*q**8 >= 64
rng = Random(37)
for _ in range(1024):
    v = rng.sample(range(q), 8)
    assert rank(v, q) == 8
    assert rank(v[:7]+v[:1], q) == 7

# Test the entire independent-translation table at smaller dimension.
for dirs in combinations(range(5), 3):
    images = {tuple(sum(c*pow(t, i, 5) for c, t in zip(cs, dirs)) % 5
                    for i in range(3)) for cs in product(range(5), repeat=3)}
    assert len(images) == 125

# Test the quotient step separately on complete graphs: D = 9 permutations
# at sizes 1 and 9. For the next size use the 9 translations of the
# 9-by-9 torus given by all pairs of steps in {-1,0,1}.
D = 9
checked = 0
for n in range(1, 14):
    N = 1
    while N < n:
        N *= D
    assert n <= N < D*n
    real = []
    edges = []
    for i in range(n):
        for a, c in product(range(D), repeat=2):
            u = i + n*a
            if u >= N:
                edges.append((i, i))
                continue
            if N <= D:
                v = (u+c) % N
            else:
                x, y = divmod(u, D)
                v = ((x+c//3-1) % D)*D + (y+c%3-1) % D
            real.append((u, v))
            edges.append((i, v % n))
    assert len(real) == N*D
    assert all(sum(i == a or i == b for a, b in edges) <= 2*D*D for i in range(n))
    for k in range(n//2+1):
        for subset in combinations(range(n), k):
            S = set(subset)
            lifts = {v for v in range(N) if v % n in S}
            assert min(len(lifts), N-len(lifts)) >= k
            count = sum(a in S and b not in S for a, b in edges)
            assert count == sum(a in lifts and b not in lifts for a, b in real)
            assert count >= k
            checked += 1

print(f"1024 rank tests and singular controls, 10 full small bases, {checked} quotient cuts")
