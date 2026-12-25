"""Run the exported iteration controller and compare all logarithm states to Python."""
from pathlib import Path
import subprocess


def unary(n):
    return "1" * n + "0"


def packet(n, tail):
    return "".join("1" + b for b in unary(n)) + "0" + tail


def state(m, i):
    r = (m + (1 << i) - 1) >> i
    return str(int(r > 1)) + packet(i, unary(r))


def dump():
    table, packets, steps = {}, {}, {}
    raw = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "OrbitCheck.lean"],
        cwd=Path(__file__).parent, text=True,
    )
    for line in raw.splitlines():
        fields = line.split()
        if fields[0] == "input":
            packets[int(fields[1])] = fields[2:]
        elif fields[0] == "next":
            steps[int(fields[1]), int(fields[2])] = fields[3]
        else:
            code, q, b, dest, action = fields
            table["-LR_01"[int(code)], q, b] = dest, action
    assert len(table) == 90 and len(packets) == 131
    for (cmd, q, b), action in table.items():
        if q != "run":
            assert action == table["-", q, b]
        elif cmd != "-":
            assert action == ("run", cmd)
    return table, packets, steps


def exercise(table, first, rounds, output):
    # Each script writes a new payload and clears any leftover nonblank cells.
    tape = dict(enumerate(first))
    head, phase, total, cost = 0, "test", 0, 2

    def tick(cmd="-"):
        nonlocal head, phase, total
        dest, op = table[cmd, phase, tape.get(head, "_")]
        assert op != "-"
        phase = dest
        if op in "LR":
            head += 1 if op == "R" else -1
        elif op == "_":
            tape.pop(head, None)
        else:
            tape[head] = op
        total += 1

    for i, new in enumerate(rounds):
        assert phase == "test" and tape[head] == "1" and head == i
        tick()
        tick()
        assert phase == "run" and head == i + 1 and i not in tape
        width = max(len(tape), len(new))
        script = "".join(bit + "R" for bit in new.ljust(width, "_")) + "L" * width
        for op in script:
            tick(op)
        tick()
        cost += len(script) + 3
        assert tape == dict(enumerate(new, i + 1))
    assert phase == "test" and tape[head] == "0"
    tick()
    tick()
    assert phase == "stop" and head == len(rounds) + 1
    assert table["-", phase, tape.get(head, "_")] == ("-", "-")
    assert tape == dict(enumerate(output, head)) and total == cost
    return total


def main():
    table, packets, steps = dump()
    total, count = 0, 0
    for m in range(131):
        depth = max(0, m - 1).bit_length()
        graph = unary(m % 7) + unary(m % 11) + unary(m) + "01"
        assert packets[m] == [packet(depth, graph), state(m, 0)]
        frames = [steps[m, i] for i in range(depth)]
        assert frames == [state(m, i + 1) for i in range(depth)]
        total += exercise(table, packets[m][1], frames, state(m, depth)[1:])
        count += depth
    assert count == len(steps)
    for u in ["", "0", "00100"]:
        total += exercise(table, "0" + u, [], u)
        total += exercise(table, "1" + u, ["1", "1100", "0"], "")
    print(f"131 headers, {count} halving rounds, 137 runs, {total} controller steps")


if __name__ == "__main__":
    main()
