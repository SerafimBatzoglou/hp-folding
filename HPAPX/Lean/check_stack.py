"""Independent interpreters for the four-stack output routine and single-tape cleanup."""
from itertools import product
import sys

lines = iter(sys.stdin)
table = {}
for q in "01234":
    for b in "_01":
        state, read, *action = next(lines).split()
        assert (state, read) == (q, b)
        table[q, b] = action


def trim(x):
    head, state = 0, "0"
    tape = dict(enumerate(x))
    for time in range(2 * len(x) + 4):
        action = table[state, tape.get(head, "_")]
        if action == ["stop"]:
            assert head == 0 and time == 2 * len(x) + 3
            assert tape == dict(enumerate(x[:-1])) and x.endswith("1")
            return x[:-1]
        state, op = action
        if op == "W_":
            tape.pop(head, None)
        elif op in ("L", "R"):
            head += 1 if op == "R" else -1
        else:
            raise ValueError(op)
    raise ValueError("did not halt")


def parse(line):
    tokens = iter(line.split())

    def read():
        op = next(tokens)
        if op == "skip":
            return (op,)
        if op == "put":
            return op, next(tokens), next(tokens)
        if op == "seq":
            return op, read(), read()
        assert op == "read"
        return op, next(tokens), {c: (int(next(tokens)), read()) for c in "_01"}

    result = read()
    assert next(tokens, None) is None
    return result


def run(program, bits, frame, time):
    data = dict(D=bits, W="", A="", F=frame)
    todo = [program]
    for _ in range(time):
        p = todo.pop()
        if p[0] == "put":
            data[p[1]] = p[2] + data[p[1]]
        elif p[0] == "seq":
            todo.extend((p[2], p[1]))
        elif p[0] == "read":
            k, actions = p[1:]
            repeat, body = actions[data[k][:1] or "_"]
            data[k] = data[k][1:]
            if repeat:
                todo.append(p)
            todo.append(body)
        else:
            assert p[0] == "skip"
    assert not todo and data["F"] == frame and not data["W"] and not data["A"]
    return data["D"]


finish, prepend = parse(next(lines)), parse(next(lines))
left, right, cat, fork, guard, loop, carry = (parse(next(lines)) for _ in range(7))
assert next(lines, None) is None
count = 0
for n in range(13):
    for bits in product("01", repeat=n):
        x = "".join(bits)
        assert run(prepend, x, "000110", 9) == "1010" + x
        leading = n - len(x.lstrip("1"))
        raised = run(carry, x, "0011", 4*leading + 5)
        assert int(raised[::-1], 2) == int(x[::-1] or "0", 2) + 1
        assert len(raised) == n + int(leading == n)
        out = run(finish, x, "", 6*n + 12)
        assert out == "11" + x[::-1]
        assert trim(trim(out[::-1])) == x
        count += 1
print(f"Checked {count} increments, {count} output programs, {count} preloads and {2*count} marker removals")

def pair(x, y):
    return "".join("1" + b for b in x) + "0" + y


small = ["".join(p) for n in range(7) for p in product("01", repeat=n)]
for x in small:
    # On x of length n, first subroutine emits 0x in 3 steps, second emits 10x in 5.
    n = len(x)
    for y in small:
        frozen = pair(y, "0001")
        assert run(fork, x, frozen, 26*n + 52) == pair("0" + x, "10" + x)
        xy = pair(x, y)
        assert run(left, xy, frozen, 5*n + 2*len(y) + 8) == x
        assert run(right, xy, frozen, 5*n + 5) == y
        assert run(cat, xy, frozen, 5*n + 5) == x + y
    assert run(guard, pair("1", x), "10", 10) == "1" + x
    assert run(guard, pair("0", x), "10", 12) == "00" + x
    for k in range(33):
        assert run(loop, "1"*k + "0" + x, "110", 2*k + 6) == x
print(f"Checked {len(small)**2} fork and projection cases, {2*len(small)} branches, "
      f"{33*len(small)} loop runs")
