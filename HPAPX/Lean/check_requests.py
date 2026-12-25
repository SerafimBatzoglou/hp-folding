"""Parse the paired little-endian words and check normalization and precision."""
from fractions import Fraction
from itertools import product
import sys

pending = set(product(range(1, 65), repeat=2))
for line in sys.stdin:
    p, q, word, num, den, precision = line.split()
    p, q = int(p), int(q)
    pending.remove((p, q))
    x = 1 + Fraction(p, q)
    i = 0
    while word[i] == "1":
        i += 2
    assert word[i] == "0"
    a, b = word[1:i:2][::-1], word[i+1:][::-1]
    assert a[0] == b[0] == "1"
    assert int(a, 2) == int(num) == x.numerator
    assert int(b, 2) == int(den) == x.denominator
    assert int(precision) == 1 + 7*q//p
assert not pending
print("Checked 4,096 paired requests, 8,192 decoded integers and 4,096 precision values")
