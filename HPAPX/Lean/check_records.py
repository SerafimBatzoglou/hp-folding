"""Read the binary formats independently and compare circuits with ternary tests."""
import itertools
import sys


def unpair(s):
    i, head = 0, []
    while s[i] == "1":
        head.append(s[i+1])
        i += 2
    assert s[i] == "0"
    return "".join(head), s[i+1:]


def count(s):
    a, b = unpair(s)
    assert set(a) <= {"1"}
    return len(a), b


def table(s):
    n, s = count(s)
    out = []
    for _ in range(n):
        a, s = unpair(s)
        out.append(a)
    assert not s
    return out


def bits(v, n):
    return format(v, f"0{n}b")[::-1]


stream = iter(sys.stdin)
examples = ["", "0", "1", "00", "01", "10", "11"]
lists = total = predicates = circuits = projections = violating = 0
for d in range(5):
    for expected in itertools.product(examples, repeat=d):
        tag, packed = next(stream).split()
        assert tag == "T" and tuple(table(packed)) == expected
        lists += 1
        total += d

for n, g, seed in itertools.product(range(1, 5), range(5), range(16)):
    tag, encoded, compiled = next(stream).split()
    assert tag == "C"
    width, b = count(encoded)
    out, data = count(b)
    rows = table(data)
    m, checks = count(compiled)
    clauses = table(checks)
    assert width == n and m == n+g and len(rows) == g and len(clauses) == g+1
    assert out == m-1-(2*seed+m-1) % m
    checked = []
    for i, row in enumerate(clauses):
        a, row = count(row)
        b, row = count(row)
        c, test = count(row)
        if i < g:
            left, rec = count(rows[i])
            right, op = count(rec)
            size = n+i
            k = g-i-1
            assert left == size-1-(seed+k) % size
            assert right == size-1-(3*seed+2*k+1) % size
            assert op == bits((seed+k) % 16, 4)
            assert [a, b, c] == [m-1-left, m-1-right, m-1-size]
            wanted = "".join(str(int(op[2*(v&1)+((v>>1)&1)] == str(v>>2))) for v in range(8))
        else:
            assert a == b == c == m-1-out
            wanted = "01010101"
        assert wanted == test, (n, g, seed, i, wanted, test)
        checked.append((a, b, c, test))
        predicates += len(test)
    circuits += 1
    for v in range(2**m):
        tag, actual = next(stream).split()
        assert tag == "P"
        state = bits(v, m)
        assert actual == state[g:]
        projections += 1
        if any(t[int(state[a])+2*int(state[b])+4*int(state[c])] == "0"
               for a, b, c, t in checked):
            violating += 1
assert next(stream, None) is None
print(lists, "tables,", total, "records,", circuits, "circuits,", predicates, "test bits,",
      projections, "projections including", violating, "violating assignments")
