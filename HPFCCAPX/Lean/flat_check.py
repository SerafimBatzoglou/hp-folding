"""Read Lean's numeric gate schedule and compare against a direct, unbounded tape."""
from itertools import product
from pathlib import Path
from subprocess import run

from source_check import unpack


def direct(m, u, w, steps, limit):
    message = [v for bit in u for v in [1, bit]] + [0] + list(unpack(w))
    tape = dict(enumerate(message))
    head = 0
    for _ in range(steps):
        op = {None: 6, 0: 1, 1: 2}[tape.get(head)] if m == 5 else m
        if not op:
            break
        if op == 1:
            head -= 1
        elif op == 2:
            head += 1
        elif op == 4:
            tape.pop(head, None)
        else:
            tape[head] = int(op == 3)
    return [tape.get(head+i, 0) for i in range(limit+1)]


def encode(n):
    return '1'*n+'0'


def pack(gates, pins):
    l, r, ops = zip(*gates)
    return (encode(3)+encode(len(l))+encode(len(pins)-1)+'0' +
            ''.join(map(encode, l+r)) + ''.join(f'{op:04b}'[::-1] for op in ops) +
            ''.join(map(encode, pins))+'011')


def check(data):
    rows = iter(data.splitlines())
    seen = set()
    calls = size = packed = 0
    for h in rows:
        tag, *fields = h.split()
        assert tag == "flat"
        m, length, k, steps, n = map(int, fields)
        case = m, length, k, steps
        assert case not in seen
        seen.add(case)
        u = [1, 0][:length]
        t = k+1
        L = 2*length+t
        width = 3*(2*(L+2*steps)+1)
        assert n == width+t*3*(1+2*t)+steps*width*25+(L+steps+1)*7
        gates = [tuple(map(int, next(rows).split())) for _ in range(n)]
        pins = [int(next(rows)) for _ in range(L+steps+1)]
        if m == 2 and length == 0 and k == 2 and steps <= 1:
            raw = next(rows)
            assert pack(gates, pins) == raw
            packed += len(raw)
        size += n
        for w in product((0, 1), repeat=t):
            state = list(w)
            for l, r, op in gates:
                assert min(l, r) >= 0 and max(l, r) < len(state) and 0 <= op < 16
                state.append((op >> (2*state[l]+state[r])) & 1)
            assert all(0 <= j < len(state) for j in pins)
            assert [state[j] for j in pins] == direct(m, u, w, steps, L+steps), (case, w)
            calls += 1
    assert seen == set(product(range(6), (0, 2), (0, 2), (0, 1, 3)))
    assert packed and calls == 360
    print(f"Checked {len(seen)} tables, {size} gates, {calls} runs, {packed} packed bits.")


if __name__ == "__main__":
    proc = run(["lake", "env", "lean", "-M3500", "-DautoImplicit=false",
                "-DwarningAsError=true", "--run", "SourceCheck.lean", "--flat"],
               cwd=Path(__file__).resolve().parent, text=True, stdout=-1)
    if proc.returncode:
        raise RuntimeError(proc.stdout[-1600:])
    check(proc.stdout)
