"""Run the Lean wrapper table on a sparse two-way tape using scripted solver actions."""

from itertools import product
from pathlib import Path
import subprocess


def transitions():
    raw = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "KeepCheck.lean"],
        cwd=Path(__file__).parent, text=True,
    )
    table = {}
    for line in raw.splitlines():
        m, q, bit, dest, op = line.split()
        table["-LR_01"[int(m)], q, bit] = dest, op
    assert len(table) == 6 * 11 * 3
    for (cmd, q, bit), action in table.items():
        if q != "run":
            assert action == table["-", q, bit]
        elif cmd != "-":
            assert action == ("run", cmd)
    return table


def packet(u, t, v):
    return "".join("1" + bit for bit in u) + "0" + "1" * t + "0" + v


def check(table, u, v, t, script, result):
    prepared = packet(u, t, v)
    origin = len(prepared) - len(v)
    tape = dict(enumerate(prepared))
    state, x, k = "scan", 0, 0
    for cost in range(7 * len(prepared) + 9):
        cmd = "-"
        if state == "run":
            assert all(i >= origin - t or i < 2 * len(u) + 1 for i in tape)
            assert x >= origin - t
            if k == 0:
                assert x == origin
            if k < len(script):
                cmd = script[k]
                k += 1
        state, op = table[cmd, state, tape.get(x, "_")]
        if op == "-":
            break
        if op in "LR":
            x += 1 if op == "R" else -1
        elif op == "_":
            tape.pop(x, None)
        else:
            tape[x] = op
    else:
        raise AssertionError("time overrun")
    n = t + script.count("R") - script.count("L")
    assert 0 <= n <= 2 * t and k == len(script)
    assert x == 0 and tape == dict(enumerate(packet(u, n, result)))
    assert cost == 4 * len(u) + 2 * t + 2 * n + len(script) + 8
    return cost, n


def cases():
    for size in range(5):
        for bits in product("01", repeat=size):
            v = "".join(bits)
            yield v, "", v
            for i in range(1, size + 1):
                yield v, "_R" * i, v[i:]
            for b in "01":
                yield v, "L" + b, b + v
                yield v, b, b + v[1:]
            for i in (1, 3, 8):
                yield v, "R" * i + "L" * i, v
                yield v, "L" * i + "R" * i, v
    for i in range(1, 13):
        for step in "LR":
            yield "", step * i, ""
            for b in "01":
                yield "", step * i + b, b


def main():
    table = transitions()
    runs = moves = low = high = 0
    for size in range(5):
        for bits in product("01", repeat=size):
            for v, script, result in cases():
                for slack in [0, 1, 7]:
                    t = len(script) + slack
                    cost, n = check(table, "".join(bits), v, t, script, result)
                    runs += 1
                    moves += cost
                    low += int(t > 0 and n == 0)
                    high += int(t > 0 and n == 2 * t)
    assert low and high
    print(f"{runs} runs, {moves} steps, {low} minimal and {high} maximal gaps")


if __name__ == "__main__":
    main()
