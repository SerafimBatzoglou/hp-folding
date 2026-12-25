"""Independent finite checks of the proposed walk and ten-query arguments.

Use all binary label tables for horizon 3 and a two-vertex mixing walk.
The two ports name destinations. Each incoming port is the old vertex,
so blindly reversing the list of outgoing ports would give wrong votes.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def predicts(table, path):
    # From the last vertex, follow the given path backwards.
    i = 1
    for v in reversed(path[:-1]):
        i = 2*i + v
    return (table[path[-1]] >> (i-1)) & 1


def vote(table, x, bit):
    return (2*(predicts(table, (x,)) == bit) +
            sum(predicts(table, (x, y)) == bit for y in range(2)))


def check_walk(table, fails):
    label = [int(vote(table, x, 1) > 2) for x in range(2)]

    def bad(x, y):
        return fails(x, y, label[x], label[y])

    delta = F(sum(bad(x, y) for x, y in product(range(2), repeat=2)), 4)
    certified = rejected = second = 0
    for path in product(range(2), repeat=4):
        z = sum(bad(a, b) for a, b in zip(path, path[1:]))
        second += z*z
        for length in (1, 2, 3):
            reject = 0
            hits = 0
            for i in range(length):
                if i > 1 or length-i-1 > 1:
                    continue
                x, y = path[i:i+2]
                a = predicts(table, path[:i+1][::-1])
                b = predicts(table, path[i+1:length+1])
                reject |= fails(x, y, a, b)
                hits += bad(x, y) and a == label[x] and b == label[y]
            assert hits <= z * reject
            certified += hits
            rejected += reject
    expected = sum(vote(table, x, label[x])*vote(table, y, label[y])*bad(x, y)
                   for x, y in product(range(2), repeat=2))
    assert certified == expected
    assert F(certified, 48) >= 3*delta/256
    assert F(second, 16) <= 27*delta + (3*delta)**2
    assert F(certified, 48)**2 <= F(rejected, 48)*F(second, 16)


# A loop may see two distinct predictions. Test asymmetry at opposite
# vertices by comparing a fixed endpoint with its own required bit.
checks = 0
for table in product(range(8), repeat=2):
    for fails in (lambda x, y, a, b: a != b,
                  lambda x, y, a, b: a != x or b != y,
                  lambda x, y, a, b: a+b != 1,
                  lambda x, y, a, b: x == y and a == b == x):
        check_walk(table, fails)
        checks += 1

# All 2^16 functions on the four-point truth-table space.
# Count additive rejections and test the self-correction constants.
linear = []
hist = Counter()
for mask in range(65536):
    if mask & 1:  # all pairs (0,x) already fail
        continue
    err = 0
    for a in range(16):
        err += sum(((mask >> a) ^ (mask >> b) ^ (mask >> (a^b))) & 1 for b in range(16))
        if err*100 >= 256:
            break
    if err*100 >= 256:
        continue
    f = [mask >> i & 1 for i in range(16)]
    assert all(f[a]+f[b] == f[a^b]+2*f[a]*f[b] for a,b in product(range(16), repeat=2))
    linear.append(f)
    bad = sum(f[a&b] != f[a]*f[b] for a,b in product(range(16), repeat=2))
    assert not bad or bad >= 64
    if not bad and any(f):
        assert sum(f[1 << j] for j in range(4)) == 1
    hist[bad] += 1
assert len(linear) == 16 and hist[0] == 5

# For a linear edge table every derivative is independent of the mask c.
# Enumerate every relation and both endpoint proof tables in this case.
good = 0
for f in linear:
    if any(f[a&b] != f[a]*f[b] for a,b in product(range(16), repeat=2)):
        continue
    for rel in range(16):
        if not f[rel]:
            continue
        for first, last in product(range(16), repeat=2):
            if any(f[(p&1)*3 + (p>>1)*12] != (first>>p)&1 or
                   f[p*5] != (last>>p)&1 for p in range(4)):
                continue
            x, y = int(first == 12), int(last == 12)
            assert first in (10,12) and last in (10,12) and (rel >> (2*x+y)) & 1
            good += 1
assert good == 32
print(f"{checks} walk systems, 65536 edge tables, {good} accepted label/relation combinations")
