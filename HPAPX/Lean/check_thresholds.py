"""Independently assemble a selector in evaluation order, then evaluate every input in parallel."""
import sys

lines = iter(sys.stdin)
circuits = gates = runs = recovered = missing = conflicts = dropped = 0


def expect(*fields):
    actual = next(lines).split()
    wanted = list(map(str, fields))
    if actual != wanted:
        raise ValueError((wanted, actual))


def first(n, mask):
    return next((i for i in range(n + 1) if mask & (1 << (n + i))), 0)


def check(n, width, cutoff, mode, inputs, solutions):
    global circuits, gates, runs, dropped
    wires = inputs.copy()
    all_true = (1 << (1 << len(wires))) - 1

    def emit(a, b, op):
        expect("G", a, b, op)
        x, y = wires[a], wires[b]
        table = ((~x & ~y), (~x & y), (x & ~y), (x & y))
        wires.append(sum(t & all_true for t, bit in zip(table, op) if bit == "1"))
        return len(wires) - 1

    def wire(i):
        return len(inputs) - 1 - i % len(inputs)

    def leaf(j):
        feasible = emit(wire(max(j - 1, 0)), wire(0), "1111" if j % 2 == 0 else "1100")
        observed = []
        if cutoff < (1 << width):
            for i in reversed(range(width)):
                value = emit(wire(i), wire(i), "0011" if i < j else "0000")
                observed.append(value)
                emit(value, value, "1100")  # The block output precedes this unused negation.
        acc = emit(wire(0), wire(0), "1111")
        for i, x in enumerate(reversed(observed)):
            acc = emit(x, acc, "1101" if cutoff & (1 << i) else "0100")
        dummy = emit(wire(0), wire(0), "0000")
        test = emit(acc, dummy, ["0011", "1100", "1111"][mode])
        return emit(feasible, test, "0001")

    def choose(j):
        if j > n:
            return leaf(0)
        flag = wire(n + j)
        yes = emit(flag, leaf(j), "0001")
        no = emit(flag, choose(j + 1), "0100")
        return emit(yes, no, "0111")

    scan = width if cutoff < (1 << width) else 0
    count = (5 + 3 * scan) * (n + 2) + 3 * (n + 1)
    expect("C", n, width, cutoff, mode, count)
    out = choose(0)
    assert out == len(inputs) + count - 1
    for mask, (length, value) in enumerate(solutions):
        feasible = length % 2 == 0 or value < (1 << (length - 1))
        score = value % (1 << width)
        target = feasible and (score <= cutoff, score > cutoff, True)[mode]
        if (wires[out] >> mask) & 1 != target:
            raise ValueError((n, width, cutoff, mode, mask, length, score))
    circuits += 1
    dropped += int(cutoff >= 1 << width and width > 0)
    gates += count
    runs += len(solutions)


for n in range(5):
    size = 2 * n + 1
    masks = range(1 << size)
    inputs = [sum(((m >> i) & 1) << m for m in masks) for i in reversed(range(size))]
    solutions = []
    for mask in masks:
        length = first(n, mask)
        word = "".join(str((mask >> i) & 1) for i in range(length))
        expect("R", n, mask, length, "x" + word)
        solutions.append((length, mask % (1 << length)))
        recovered += 1
        missing += int(mask >> n == 0)
        conflicts += int((mask >> n).bit_count() > 1)
    for width in range(5):
        for cutoff in range((1 << width) + 2):
            for mode in range(3):
                check(n, width, cutoff, mode, inputs, solutions)

if next(lines, None) is not None:
    raise ValueError("trailing records")
print(f"Matched {recovered} recoveries ({missing} missing, {conflicts} conflicting), "
      f"{circuits} selectors ({dropped} discarded nonempty scans), {gates} gates, {runs} runs")
