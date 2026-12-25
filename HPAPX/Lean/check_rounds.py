"""Independent check of integer padding, variable counts, serialization and reverse order."""
import sys

lines = iter(sys.stdin)
sizes = decoded = radix = variables_changed = repairs = 0


def expect(*items):
    actual = next(lines).split()
    if list(map(str, items)) != actual:
        raise ValueError((items, actual))


for n in range(258):
    for base in (2, 3, 4, 5, 7, 16, 31, 257):
        exponent, power = 0, 1
        while power < n:
            power *= base
            exponent += 1
        expect("L", n, base, exponent, power, exponent, max(n - 1, 0).bit_length())
        radix += 1

for i in range(24):
    r, v = i + 1, 3 + i % 4
    schedule = [(r, v)]
    while len(schedule) <= i.bit_length():
        r, v = 2 * r, r % 6 + 1
        schedule.append((r, v))
    expect("A", *schedule[0], len(schedule) - 1, *schedule[-1])
    for j, (rows, count) in enumerate(schedule):
        size = 2 * (rows + count) + 2
        for row in range(rows):
            arity = sum(2 * ((row + a) % count) + 1 for a in range(3))
            size += 2 * (arity + 8) + 1
        m = max(rows, count)
        room = 12 * m * m + 27 * m + 2
        assert size <= room
        expect("P", j, rows, count, size, room)
        sizes += 1
        variables_changed += int(j > 0 and count != schedule[j - 1][1])
    for mask in range(1 << v):
        state = [(mask >> h) & 1 for h in range(v)]
        for j in range(len(schedule) - 2, -1, -1):
            rows, count = schedule[j]
            state = [state[(2 * k + 1 + rows) % len(state)] ^ ((k + rows // 3) & 1)
                     for k in range(count)]
            if j == 0 and state[0]:
                state = [0] * count
                repairs += 1
        expect("B", mask, "".join(map(str, state)))
        decoded += 1

if next(lines, None) is not None:
    raise ValueError("trailing records")
print(f"Matched {radix} radix cases, {sizes} systems, {variables_changed} variable count changes, "
      f"{decoded} assignments including {repairs} repairs")
