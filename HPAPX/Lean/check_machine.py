"""Independent expectations for each time slice of the eight-state machine."""
import sys

stream = iter(sys.stdin)
patterns = ((), (1,), (0, 1), (1, 0), (0, 0), ("T", 0), (1, "F"))
runs = max_size = gates = 0
for p in patterns:
    for time in range(7):
        assert next(stream).split() == ["T", str(time)]
        # Evaluate four inputs in parallel as masks. Gate zero always
        # prepends a wire, so address i reads the (i+1)st last element.
        wires = [0b1100, 0b1010]
        for line in stream:
            row = line.split()
            if row[0] == "O":
                index = int(row[1])
                assert 0 <= index < len(wires)
                output = wires[-1-index]
                break
            gate, left, right, table = row
            assert gate == "G" and len(table) == 4 and set(table) <= set("01")
            a, b = int(left), int(right)
            assert 0 <= a < len(wires) and 0 <= b < len(wires)
            u, v = wires[-1-a], wires[-1-b]
            wires.append(sum(int(table[2*((u >> k) & 1)+((v >> k) & 1)]) << k
                             for k in range(4)))
        else:
            raise AssertionError("missing output")
        log = "".join(str((output >> k) & 1) for k in range(4))
        size = len(wires)-2
        # Enumeration has 8 states and 24 combinations of state and head.
        assert 0 <= size <= (time+1)*(8+(2*time+1)*3)*(1+24*4)
        max_size = max(max_size, size)
        gates += size
        wanted = ""
        for k in range(4):
            bits = [(k >> i) & 1 if isinstance(i, int) else int(i == "T") for i in p]
            a, b = (bits + [0, 0])[:2]
            # First read a, then move right to b. Erase b, return to a,
            # write XOR on the first cell, then halt.
            wanted += str((a, b, 0, a, a ^ b, a ^ b, a ^ b)[time])
            runs += 1
        assert wanted == log, (p, time, log, wanted)
assert next(stream, None) is None
print(f"{runs} runs, {gates} total gates, maximum circuit size {max_size}")
