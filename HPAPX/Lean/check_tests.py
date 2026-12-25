"""Project the actual emitted CNFs onto their original Boolean inputs."""
import sys


def read_formula(stream):
    kind, count, width = next(stream).split()
    assert kind == "clauses"
    result = []
    for _ in range(int(count)):
        args = list(map(int, next(stream).split()))
        assert len(args) == 6
        row = list(zip(args[::2], args[1::2]))
        assert all(0 <= i < int(width) and s in (0, 1) for i, s in row)
        result.append(row)
    return result, int(width)


def bit(x, i):
    return (x >> i) & 1


def satisfied(row, x):
    return any(bit(x, i) == b for i, b in row)


def check(stream):
    total = 0
    pairs = 0
    for k in range(3):
        for mask in range(1 << (1 << k)):
            assert next(stream).strip() == f"test {k} {mask}"
            clauses, width = read_formula(stream)
            assert width == k + (k+1)*(1 << k)
            assert len(clauses) == (k+2)*(1 << k)
            seen = 0
            for x in range(1 << width):
                if all(satisfied(c, x) for c in clauses):
                    seen |= 1 << (x % (1 << k))
            assert seen == mask, (k, mask, seen)
            total += 1 << width
            pairs += 1
    assert next(stream).strip() == "split"
    clauses, width = read_formula(stream)
    assert width == 6 and len(clauses) == 14
    for x in range(64):
        code, v, a, b = next(stream).split()
        assert code == "round" and x == int(v)
        maj = [int(sum(bit(x, 3*i+j) for j in range(3)) >= 2) for i in range(2)]
        assert [int(a), int(b)] == maj
        cut = sum(bit(x, 3*i+j) != bit(x, 3*i+((j+1) % 3))
                  for i in range(2) for j in range(3))
        failures = sum(not satisfied(c, x) for c in clauses[2:])
        assert failures == cut
        changed = sum(bit(x, i) != maj[i//3] for i in range(6))
        assert changed <= failures
    assert not list(stream)
    print(f"Passed {pairs} predicates, {total} complete assignments, 64 split assignments")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check(iter(sys.stdin))
