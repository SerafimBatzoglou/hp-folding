"""Build the window from transition semantics without any size or position formulas."""
import itertools
import sys

stream = iter(sys.stdin)
symbols = (None, False, True)
total = blocks = variables = 0


def fixture(dup, src, j, ticks):
    global variables
    states = (0, 1, 0) if dup else (0, 1)
    base = 11
    rows = []

    def gate(a, b, table):
        assert 0 <= a < base+len(rows) and 0 <= b < base+len(rows)
        rows.append(["G", str(a), str(b), table])
        return base+len(rows)-1

    def const(w, v):
        return gate(w, w, "1111" if v else "0000")

    radius = 6 + ticks
    values = [z for b in src for z in (True, b)] + [False]
    wires = {}
    for q in states:
        wires[q] = const(6, q == 0)
    for pos in range(-radius, radius+1):
        for sym in symbols:
            if len(values) <= pos < len(values)+j:
                index = 6 - (pos-len(values))
                table = "".join(str(int(bool(i) == sym)) for i in (0, 0, 1, 1))
                wires[pos, sym] = gate(index, index, table)
                variables += 1
            else:
                val = values[pos] if 0 <= pos < len(values) else None
                wires[pos, sym] = const(6, val == sym)
    for _ in range(ticks):
        radius -= 1
        after = {}
        names = [*states, *itertools.product(range(-radius, radius+1), symbols)]
        for name in names:
            terms = []
            for q, h in itertools.product(states, symbols):
                enabled = gate(wires[q], wires[0, h], "0001")
                if q == 0:
                    change, delta, write = 1, (-1 if h is None else int(h)), h is False
                    value = None
                elif h is None:
                    change, delta, write, value = 1, 0, False, None
                else:
                    change, delta, write, value = 0, 0, True, not h
                if isinstance(name, int):
                    out = const(wires[0, None], change == name)
                else:
                    pos, sym = name
                    if write and pos == 0:
                        out = const(wires[0, None], value == sym)
                    else:
                        out = wires[pos+delta, sym]
                terms.append(gate(enabled, out, "0001"))
            acc = const(wires[0, None], False)
            for entry in reversed(terms):
                acc = gate(entry, acc, "0111")
            after[name] = acc
        wires = after
    return rows, wires[1, True]


for case in itertools.product((False, True), ((), (True, False)), range(4), range(4)):
    expected, out = fixture(*case)
    assert next(stream).split() == ["D", str(len(expected)), str(out)], case
    for i, row in enumerate(expected):
        actual = next(stream).split()
        assert actual == row, (case, i, actual, row)
        total += 1
    blocks += 1
assert next(stream, None) is None
print(blocks, "full simulations,", total, "gate records,", variables, "variable tape gates")
