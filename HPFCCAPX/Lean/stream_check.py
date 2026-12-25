"""Interpret Lean's generated RAM and TM0 programs independently, down to the raw tape."""
from itertools import product
from pathlib import Path
from subprocess import run

from ram_check import initial, program


def simulate(table, data, result, limit):
    tape = {i: int(b)+1 for i, b in enumerate(data)}
    state = head = 0
    for tick in range(limit+1):
        op = table[3*state+tape.get(head, 0)]
        if op == "halt":
            assert state == 4 and head == min(0, len(data)-len(result))
            assert tape == {head+i: int(b)+1 for i, b in enumerate(result)}
            return tick
        state, kind, val = op.split()
        state, val = int(state), int(val)
        if kind == "M":
            head += val
        elif val:
            assert kind == "W"
            tape[head] = val
        else:
            assert kind == "W"
            tape.pop(head, None)
    raise AssertionError(data)


def check(text):
    lines = text.splitlines()
    erase, prepend = lines[:15], lines[15:30]
    programs = list(map(program, lines[30:]))
    assert len(programs) == 7
    words = [''.join(w) for k in range(5) for w in product("01", repeat=k)]
    pairs = list(product(words, repeat=2))
    pairs += [('01'*j, '10100'*k) for j in (0, 30, 100) for k in (4, 10, 15)]
    overlap = runs = 0
    for u, a in pairs:
        assert simulate(prepend, a, '0'+a, 2) == 2
        ideal = [u, a, '1001', a[:max(0, a.rfind('1'))], a.ljust(len(a)**2, '0')]
        n, k = len(a), len(u)**2
        ideal += ['1'*n+'0'+'1'*(2*n*n)+'0'+'1'*7+'0', (a+'1').ljust(k+1, '0')[:k+1]]
        for code, want in zip(programs, ideal):
            mem = initial(u, a)
            code(mem)
            out = want+'01'
            assert mem[0] == 100 and mem[1] == len(out)
            assert all(mem[100+j] == int(b) for j, b in enumerate(out))
            assert mem[7] >= 100
            overlap += int(mem[7] < 100+len(out))
            for z in (out, out[:-1]):
                assert simulate(erase, z, z[:-1], 3*len(z)+2) == 3*len(z)+2
            runs += 1
    assert overlap > 0
    print(f"Checked {runs} RAM runs, {overlap} overlapping copies "
          f"and {len(pairs)+2*runs} TM0 runs.")


if __name__ == "__main__":
    proc = run(["lake", "env", "lean", "-M3500", "-DautoImplicit=false",
                "-DwarningAsError=true", "--run", "StreamProbe.lean"],
               cwd=Path(__file__).resolve().parent, text=True, stdout=-1)
    if proc.returncode:
        raise RuntimeError(proc.stdout[-1600:])
    check(proc.stdout)
